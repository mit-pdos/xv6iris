/-
MachToy: the first UART's root under its standing promise (task M3a).

The root thread of the first UART owes a standing promise `pops b`: more than `b` bytes are sent,
or the queue is empty, or the era is over.  It keeps it for ever.  In a model update in front of
its restart, and in front of its transmit arm's step, it opens the UART's invariant and the era's
registry; where more than `b` bytes are sent or the queue is empty it discharges `pops b` and
makes `pops w` anew, `w` the bytes sent then.  Between renewals it waits on the fairness of its
transmit arm: a refused arm gives a credit that pays the next restart.

This file holds the pieces in the order the proof uses them.

* The toy's instance of an era at a thread with the toy's group (`toyI`).
* The resource that discharges `pops b` in both cases (`rootR`, `guar_rootR`): a quarter of the
  UART's mirror at a state where more than `b` bytes are sent or the queue is empty, with the
  era's certificate.  The promise's own goal formula is "generation `g` is over".
* Making and discharging the root's promise in an opened registry (`rootPromise_create`,
  `rootPromise_discharge`).
* The UART's invariant for the link (`uartLinkInv`, `linkR`): the other quarter of the mirror,
  the primary's counter, the root's current promise with its record and its bound, the bytes
  sent, and the promises a waiter has seen (`SeenOk`).
* The root's front (`root_front`) and one step (`root_step`, through `wpDevAt_localD` of
  `MachCSL/WpDevDead.lean`, whose accessor may answer that the era is over).
* The root's loop (`root_loop`, by Löb induction at the restart; `root_start` at its first
  promise): the restart, the body's choice, the transmit and the receive arms.
* What the waiting primary gets (`uart_peek`, `uart_seen_discharged`, `uart_share_acc`,
  `guar_sendsR`), the invariant's side of its stores (`uart_store_au`), and the boot's part
  (`uart_boot`).

Only the overlay has this file.
-/
import MachToy.Group
import MachToy.TracePred
import MachCSL.WpDevDead

noncomputable section

namespace MachToy

open Iris Iris.BI Iris.ProofMode Iris.Std MachCSL
open Lantana (OblMap OblId OblIds TrSpec ThreadId)
open scoped Lantana Lantana.Measure

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Lantana.Parent) OblMap] [MonoListG GF (OblId × Tag)]

/-- The toy's group, as the instance of this section. -/
local instance toyGroupInst : MachGroupGS GF := toyGroup

/-- The cameras of the registry at the toy's tags, as the toy's group has them. -/
local instance toyRegG : Lantana.CrashRegistryG GF Tag where
  memberG := MachFixedGS.memberG
  recordG := inferInstance
  logG := inferInstance

/-- The toy's instance of era `E`, generation `gen`, at the thread `j`, with the toy's group and
the free claim. -/
@[reducible] def toyI (E : EraGS) (gen : Nat) (j : ThreadId) : MachGS GF :=
  MachGS.ofEra E gen (fun _ _ => iprop(True)) (fun _ => true_intro) j

/-! ## The resource that discharges `pops b` -/

/-- A quarter of the first UART's mirror in era `E` at a state where more than `b` bytes are
sent or the queue is empty, with the era's certificate. -/
def rootR (g : Nat) (E : EraGS) (b : Nat) (u : UartState) : IProp GF :=
  iprop(devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗ genCertAt0 g E ∗
    ⌜b < u.wire.length ∨ u.tx = []⌝)

/-- **The discharging resource guarantees the goal of `pops b`.**  While era `g` is live, the
quarter agrees with the era's devices; otherwise the certificate says that the generation is
past `g`. -/
theorem guar_rootR (g : Nat) (E : EraGS) (b : Nat) (u : UartState) :
    ⊢@{IProp GF} Lantana.guar (rootR g E b u) ((eraSpec (GF := GF) g).goal (Tag.pops b)) := by
  show ⊢@{IProp GF} Lantana.guar (rootR g E b u) ((toyReadings (GF := GF)).goal g (Tag.pops b))
  rw [toyReadings_goal]
  refine Lantana.guar_state (fun σ _ => goalAt g (Tag.pops b) σ) _ fun σ es tp => ?_
  by_cases hl : threadLive σ g
  · unfold rootR genCertAt0
    iintro ⟨Hsi, Hu, ⟨-, -, #Hreg⟩, %hu⟩
    ihave Hera := stateInterp_eraInterp hl $$ [Hsi Hreg]
    · iframe Hsi Hreg
    unfold eraInterp
    icases Hera with ⟨-, -, -, Hdev⟩
    ihave %he := devInterp_uart0_share $$ [Hdev Hu]
    · iframe Hdev Hu
    ipureintro
    show b < uartSent σ ∨ ¬ uartQueued σ ∨ g < σ.gen
    unfold uartSent uartQueued
    rw [show σ.m.devs.wire .uart0 = UartState.wire (σ.m.devs.st (.uart .uart0)) from rfl, he]
    rcases hu with h | h
    · exact .inl h
    · exact .inr (.inl fun hq => hq h)
  · rw [stateInterp_eq]
    unfold rootR genCertAt0 powerInterp
    iintro ⟨⟨⟨Hgen, Hstart, -⟩, -⟩, -, ⟨#Hborn, #Hstarted, -⟩, -⟩
    ihave %hb := genAuth_born _ _ $$ Hgen Hborn
    ihave %hs := startAuth_started _ _ $$ Hstart Hstarted
    ipureintro
    refine .inr (.inr ?_)
    rcases Nat.lt_or_ge g σ.gen with h | h
    · exact h
    · have hg : σ.gen = g := Nat.le_antisymm h hb
      have hp : σ.pow = false := by
        cases hp : σ.pow
        · rfl
        · exact absurd ⟨hp, hg⟩ hl
      simp [startCount, hp, hg] at hs

/-! ## The root's promise in an opened registry -/

/-- The root's records of its promise `k`, `pops b`, made under its thread `j` in era `g`'s
registry `γr`: its thread's children, the promise's children, its persistent part, with the left
formula `True` and the goal formula "generation `g` is over".  The promise's record
(`CrashRegistry.own`) is the UART's invariant's, so that a waiter can see the promise is not
discharged. -/
def rootRec (γr : Lantana.CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId) (b : Nat) :
    IProp GF :=
  iprop(Lantana.CrashRegistry.kids γr (.thread j) {k} ∗
    Lantana.CrashRegistry.kids γr (.obl k) ∅ ∗
    Lantana.CrashRegistry.promisePers (eraSpec (GF := GF) g) k (Tag.pops b) iprop(True)
      (genDead g))

/-- The left side of every promise of the toy's group reads `True`. -/
theorem guar_toyLeft (g : Nat) (t : Tag) :
    ⊢@{IProp GF} Lantana.guar iprop(True) ((eraSpec (GF := GF) g).left t) := by
  show ⊢@{IProp GF} Lantana.guar iprop(True) ((toyReadings (GF := GF)).left g t)
  rw [toyReadings_left]
  exact Lantana.guar_true

/-- "Generation `g` is over" guarantees the goal of every promise of the toy's group. -/
theorem guar_toyGoal (g : Nat) (t : Tag) :
    ⊢@{IProp GF} Lantana.guar (genDead g) ((eraSpec (GF := GF) g).goal t) :=
  guar_genDead_toyGoal g t

/-- **A promise `pops b` made under the root**, in an opened registry whose root has no child:
the obligation, not registered before, joins the root's bill at layer 0, with a reserve `μ`. -/
theorem rootPromise_create {γr : Lantana.CrashRegistry.Names} {tags : OblMap Tag} {g : Nat}
    {j : ThreadId} {Em : CoPset} (b : Nat) (μ : Lantana.Measure) :
    Lantana.CrashRegistry.opened (eraSpec (GF := GF) g) γr tags ⊢
      Lantana.CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      |={Em}=>m ∃ k, ⌜get? tags k = none⌝ ∗
        Lantana.CrashRegistry.opened (eraSpec g) γr (insert tags k (Tag.pops b)) ∗
        rootRec γr g j k b ∗ Lantana.CrashRegistry.own γr k (Tag.pops b) (.thread j) ∗
        Lantana.Wit.layer k 0 ∗ Lantana.Obl.fuel k 0 μ ∗ billIs j {k} := by
  iintro Ho Hk Hb
  have hc := Lantana.CrashRegistry.promise_create_true (S := eraSpec (GF := GF) g) (E := Em)
    (γ := γr) (tags := tags) (p := .thread j) (K := ∅)
    (Tag.pops b) (genDead g) (guar_toyLeft g (Tag.pops b))
  rw [show (eraSpec (GF := GF) g).layer (Tag.pops b) = (0 : Lantana.Layer) from rfl] at hc
  icases hc $$ Ho Hk with ⟨Kp, Hcr⟩
  imod bill_obl_new (E := Em) (0 : Lantana.Layer) μ $$ Hb Kp
    with ⟨%k, -, Hb, Kp, Kk, Oa, #W, Hf⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · inext
    iapply guar_toyGoal
  imodintro
  iexists k
  rw [show (∅ : OblIds).insert k = {k} from rfl]
  iframe Ho Hb W Hf
  isplitr
  · ipureintro
    exact hk
  unfold rootRec
  iframe Hk Hown Hkk U

/-- **The root's promise discharged** with a resource `R` that guarantees its goal: the registry
at the tags without it, the root with no child, `R` back, and the record that it is
discharged. -/
theorem rootPromise_discharge {γr : Lantana.CrashRegistry.Names} {tags : OblMap Tag} {g : Nat}
    {j : ThreadId} {k : OblId} {b : Nat} {Em : CoPset}
    (hN : ↑((eraSpec (GF := GF) g).oblN.@k) ⊆ Em) (R : IProp GF)
    (hR : ⊢ Lantana.guar R ((eraSpec (GF := GF) g).goal (Tag.pops b))) :
    Lantana.CrashRegistry.opened (eraSpec (GF := GF) g) γr tags ⊢ rootRec γr g j k b -∗
      Lantana.CrashRegistry.own γr k (Tag.pops b) (.thread j) -∗ R -∗
      |={Em}=>m Lantana.CrashRegistry.opened (eraSpec g) γr (delete tags k) ∗
        Lantana.CrashRegistry.kids γr (.thread j) ∅ ∗ R ∗ Lantana.Obl.discharged k := by
  unfold rootRec
  iintro Ho ⟨Hk, Hkk, #U⟩ Hown HR
  imod Lantana.CrashRegistry.promise_discharge_drop hN (R := R) $$ Ho Hown Hkk Hk U [] HR
    with ⟨Ho, Hk, HR, #Hd⟩
  · inext
    iapply hR
  imodintro
  rw [show ({k} : OblIds).erase k = ∅ from Lantana.OblIds.erase_singleton k]
  iframe Ho Hk HR Hd

/-! ## The UART's invariant for the link -/

section inv
variable [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)]

/-- Half of the record of the root's current promise: its identifier `k`, its bound `b`, and
whether the root has seen the queue not empty at its transmit arm since the promise was made. -/
def popsCur (γp : GName) (k : OblId) (b : Nat) (f : Bool) : IProp GF :=
  γp ↪VAR{.own (1 : Qp).half} ((k, b, f) : OblId × Nat × Bool)

instance popsCur_timeless (γp : GName) (k : OblId) (b : Nat) (f : Bool) :
    Timeless (popsCur (GF := GF) γp k b f) := by
  unfold popsCur; infer_instance

/-- The bytes sent, exactly: the invariant's counter at the wire's length. -/
def sentAuth (γs : GName) (n : Nat) : IProp GF := MonoNat.auth_own γs (.own 1) (MaxNat.ofNat n)

/-- At least `n` bytes are sent in the era: persistent. -/
def sentLb (γs : GName) (n : Nat) : IProp GF := MonoNat.lb_own γs (MaxNat.ofNat n)

instance sentLb_persistent (γs : GName) (n : Nat) : Persistent (sentLb (GF := GF) γs n) := by
  unfold sentLb; infer_instance

/-- The bound of the root's current promise, exactly. -/
def boundAuth (γb : GName) (b : Nat) : IProp GF := MonoNat.auth_own γb (.own 1) (MaxNat.ofNat b)

/-- The bound of the root's current promise is at least `b`: persistent. -/
def boundLb (γb : GName) (b : Nat) : IProp GF := MonoNat.lb_own γb (MaxNat.ofNat b)

instance boundLb_persistent (γb : GName) (b : Nat) : Persistent (boundLb (GF := GF) γb b) := by
  unfold boundLb; infer_instance

theorem boundAuth_update (γb : GName) (n m : Nat) (h : n ≤ m) :
    boundAuth (GF := GF) γb n ⊢ |==> (boundAuth γb m ∗ boundLb γb m) := by
  unfold boundAuth boundLb
  iintro H
  iapply MonoNat.own_update γb (MaxNat.ofNat n) (MaxNat.ofNat m)
    (by simp only [MaxNat.le_toNat]; omega) $$ H

theorem boundAuth_lb (γb : GName) (n : Nat) :
    boundAuth (GF := GF) γb n ⊢ boundAuth γb n ∗ boundLb γb n := by
  unfold boundAuth boundLb
  iintro H
  ihave #Hl := MonoNat.lb_own_get $$ H
  iframe H Hl

theorem boundAuth_lb_le (γb : GName) (n m : Nat) :
    boundAuth (GF := GF) γb n ∗ boundLb γb m ⊢ ⌜m ≤ n⌝ := by
  unfold boundAuth boundLb
  iintro ⟨H1, H2⟩
  ihave %h := MonoNat.auth_lb_own_valid γb _ _ _ $$ H1 H2
  ipureintro
  have := h.2
  simpa [MaxNat.le_toNat] using this

/-- The promises a waiter has seen, `(k, b)` each, under the current one `(k₀, b₀)` at the state
`u`: the current one, seen while the queue was not empty or more than `b₀` bytes were sent, or
one whose bound is below the current bound. -/
def SeenOk (L : List (OblId × Nat)) (k₀ : OblId) (b₀ : Nat) (u : UartState) : Prop :=
  ∀ p ∈ L, (p = (k₀, b₀) ∧ (u.tx ≠ [] ∨ b₀ < u.wire.length)) ∨ p.2 < b₀

/-- A waiter has seen the promise `k`, `pops b`, at position `i` of the list. -/
def popsSeen (γl : GName) (i : Nat) (k : OblId) (b : Nat) : IProp GF :=
  MonoList.idx_own γl i ((k, b) : OblId × Nat)

instance popsSeen_persistent (γl : GName) (i : Nat) (k : OblId) (b : Nat) :
    Persistent (popsSeen (GF := GF) γl i k b) := by
  unfold popsSeen; infer_instance

/-- What the first UART's invariant holds beside its quarter of the mirror, at the state `u`:
half of the primary's counter at some `n` with the pinned facts and, at 3, the durable fact; half
of the record of the root's current promise `(k, b, f)`, with `b` at most the bytes sent and, if
`f`, the queue not empty or more than `b` bytes sent; the promise's layer, 0; the counter of the
bytes sent; the promise's record in the registry `γr`, under the root's thread `j`; the
current bound's counter; and the promises a waiter has seen. -/
def linkR (γ γp γs γl γb : GName) (γr : Lantana.CrashRegistry.Names) (j : ThreadId)
    (u : UartState) : IProp GF :=
  iprop(∃ (n : Nat) (k : OblId) (b : Nat) (f : Bool) (L : List (OblId × Nat)),
    MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗ ⌜UartPinned n u⌝ ∗
    (⌜n < 3⌝ ∨ sectorDone) ∗ popsCur γp k b f ∗
    ⌜b ≤ u.wire.length ∧ (f = true → u.tx ≠ [] ∨ b < u.wire.length)⌝ ∗
    Lantana.Wit.layer k 0 ∗ sentAuth γs u.wire.length ∗
    Lantana.CrashRegistry.own γr k (Tag.pops b) (.thread j) ∗ boundAuth γb b ∗
    MonoList.auth_own γl (.own 1) L ∗ ⌜SeenOk L k b u⌝)

/-- **The first UART's invariant for the link**, at era `E` and the root's thread `j`: a quarter
of the mirror beside `linkR`; the link holds the other quarter. -/
def uartLinkInv (γ γp γs γl γb : GName) (E : EraGS) (j : ThreadId) : IProp GF :=
  inv (uartN .uart0)
    iprop(∃ u : UartState, devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗
      linkR γ γp γs γl γb E.regNames j u)

instance uartLinkInv_persistent (γ γp γs γl γb : GName) (E : EraGS) (j : ThreadId) :
    Persistent (uartLinkInv (GF := GF) γ γp γs γl γb E j) := by
  unfold uartLinkInv; infer_instance

theorem popsCur_agree (γp : GName) (k k' : OblId) (b b' : Nat) (f f' : Bool) :
    popsCur (GF := GF) γp k b f ∗ popsCur γp k' b' f' ⊢ ⌜k = k' ∧ b = b' ∧ f = f'⌝ := by
  unfold popsCur
  iintro ⟨H1, H2⟩
  ihave %h := ghost_var_agree γp ((k, b, f) : OblId × Nat × Bool) _ (k', b', f') _ $$ H1 H2
  ipureintro
  simpa using h

theorem popsCur_update (γp : GName) (k k' : OblId) (b b' : Nat) (f f' : Bool) :
    popsCur (GF := GF) γp k b f ∗ popsCur γp k b f ⊢
      |==> (popsCur γp k' b' f' ∗ popsCur γp k' b' f') := by
  unfold popsCur
  iintro ⟨H1, H2⟩
  iapply ghost_var_update_halves ((k', b', f') : OblId × Nat × Bool) γp _ _ $$ H1 H2

theorem sentAuth_lb (γs : GName) (n : Nat) :
    sentAuth (GF := GF) γs n ⊢ sentAuth γs n ∗ sentLb γs n := by
  unfold sentAuth sentLb
  iintro H
  ihave #Hl := MonoNat.lb_own_get $$ H
  iframe H Hl

theorem sentAuth_lb_le (γs : GName) (n m : Nat) :
    sentAuth (GF := GF) γs n ∗ sentLb γs m ⊢ ⌜m ≤ n⌝ := by
  unfold sentAuth sentLb
  iintro ⟨H1, H2⟩
  ihave %h := MonoNat.auth_lb_own_valid γs _ _ _ $$ H1 H2
  ipureintro
  have := h.2
  simpa [MaxNat.le_toNat] using this

theorem sentAuth_update (γs : GName) (n m : Nat) (h : n ≤ m) :
    sentAuth (GF := GF) γs n ⊢ |==> sentAuth γs m := by
  unfold sentAuth
  iintro H
  imod MonoNat.own_update γs (MaxNat.ofNat n) (MaxNat.ofNat m)
    (by simp only [MaxNat.le_toNat]; omega) $$ H with ⟨H, -⟩
  imodintro
  iexact H

/-- The era's group's namespace is apart from the first UART's invariant. -/
theorem eraGroupN_subset_diff_uartN (g : Nat) :
    (↑(eraGroupN g) : CoPset) ⊆ ⊤ \ ↑(uartN .uart0) := by
  intro p hp
  refine Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint nroot (by decide : "eraGroup" ≠ "toyuart0") p
    ⟨nclose_subseteq (ndot nroot "eraGroup") g p hp, h'⟩

instance devShareAt_timeless (E : EraGS) (d : DevId) (q : Qp) (s : DevSt d) :
    Timeless (devShareAt (GF := GF) E d q s) := by
  unfold devShareAt; infer_instance

instance linkR_timeless (γ γp γs γl γb : GName) (γr : Lantana.CrashRegistry.Names)
    (j : ThreadId) (u : UartState) : Timeless (linkR (GF := GF) γ γp γs γl γb γr j u) := by
  unfold linkR sentAuth boundAuth; infer_instance

/-! ## The root's front: renew or keep -/

/-- The seen promises after a renewal from `(k, b)` to `(k', w)`, `w` the bytes sent, for a
reason: more than `b` sent or the queue empty. -/
theorem seenOk_renew {L : List (OblId × Nat)} {k k' : OblId} {b : Nat} {u : UartState}
    (h : SeenOk L k b u) (hb : b ≤ u.wire.length) (hc : b < u.wire.length ∨ u.tx = []) :
    SeenOk L k' u.wire.length u := by
  intro p hp
  right
  rcases h p hp with ⟨rfl, ht⟩ | hlt
  · rcases hc with hc | hc
    · exact hc
    · rcases ht with ht | ht
      · exact absurd hc ht
      · exact ht
  · exact Nat.lt_of_lt_of_le hlt hb

/-- **The root's front**, a model update in front of one of its steps.  It opens the first UART's
invariant and the era's registry.  If the registry is dead, the era is over, and the bill is
given back.  If more than `b` bytes are sent or the queue is empty, it discharges `pops b` with
the invariant's quarter and makes `pops w`, `w` the bytes sent, with the reserve `ℵ + ℵ · ▽`;
the promise's record goes to the invariant, and the current bound moves to `w`.  Otherwise it
keeps `pops b`: then exactly `b` bytes are sent, the queue is not empty, and the root's record
says so (`f`). -/
theorem root_front (γ γp γs γl γb : GName) (E : EraGS) (g : Nat) (j : ThreadId) (k : OblId)
    (b : Nat) (f : Bool) (n₀ : Nat) :
    uartLinkInv (GF := GF) γ γp γs γl γb E j ∗
      Lantana.CrashRegistry.registry (eraSpec g) E.regNames ∗
      genCertAt0 g E ∗ rootRec E.regNames g j k b ∗ popsCur γp k b f ∗ billIs j {k} ∗
      sentLb γs n₀ ⊢
    |={⊤}=>m ((genDead g ∗ billIs j {k}) ∨
      (rootRec E.regNames g j k b ∗ popsCur γp k b true ∗ billIs j {k} ∗ ⌜n₀ ≤ b⌝) ∨
      (∃ (k' : OblId) (w : Nat), rootRec E.regNames g j k' w ∗ popsCur γp k' w false ∗
        billIs j {k'} ∗ Lantana.Obl.fuel k' 0 (ℵ + ℵ * ▽) ∗ Lantana.Wit.layer k' 0 ∗
        sentLb γs w)) := by
  have hN := eraGroupN_subset_diff_uartN g
  iintro ⟨#Hinv, #Hreg, #Hcert, Hrec, Hcur, Hbill, #Hlb⟩
  unfold uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n, %k₁, %b₁, %f₁, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown, Hba,
    Hl, %hseen⟩
  ihave %hag := popsCur_agree γp k k₁ b b₁ f f₁ $$ [Hcur Hcur']
  · iframe Hcur Hcur'
  obtain ⟨rfl, rfl, rfl⟩ := hag
  ihave %hle := sentAuth_lb_le γs u.wire.length n₀ $$ [Hsa Hlb]
  · iframe Hsa Hlb
  imod Lantana.CrashRegistry.registry_acc ((eraSpec (GF := GF) g).regN_subset hN) $$ Hreg
    with ⟨H, Hcl⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · by_cases hc : b < u.wire.length ∨ u.tx = []
    · -- renew: discharge with the quarter, make `pops w`
      icases Lantana.CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
      imod rootPromise_discharge ((eraSpec (GF := GF) g).oblN_ndot_subset_diff hN k)
        (rootR g E b u) (guar_rootR g E b u) $$ Ho Hrec Hown [Hq] with ⟨Ho, Hk, HR, #Hdis⟩
      · unfold rootR; iframe Hq Hcert; ipureintro; exact hc
      imod bill_erase_discharged $$ Hbill Hdis with Hbill
      rw [Lantana.OblIds.erase_singleton]
      imod rootPromise_create (u.wire.length) (ℵ + ℵ * ▽) $$ Ho Hk Hbill
        with ⟨%k', %hk', Ho, Hrec', Hown', #Hlay', Hfuel, Hbill⟩
      imod popsCur_update γp k k' b u.wire.length f false $$ [Hcur Hcur'] with ⟨Hcur, Hcur'⟩
      · iframe Hcur Hcur'
      imod boundAuth_update γb b u.wire.length hfact.1 $$ Hba with ⟨Hba, -⟩
      ihave HL := (show (eraSpec (GF := GF) g).link tags ⊢ toyLink g tags from .rfl) $$ HL
      ihave HL := toyLink_delete_pops (g := g) ht $$ HL
      ihave HL := toyLink_insert_pops (g := g) u.wire.length hk' $$ HL
      ihave HL := (show toyLink g (insert (delete tags k) k' (Tag.pops u.wire.length)) ⊢
        (eraSpec (GF := GF) g).link (insert (delete tags k) k' (Tag.pops u.wire.length))
        from .rfl) $$ HL
      imod Hcl $$ [Ho HL] with -
      · ileft
        iexists _
        iframe Ho HL
      unfold rootR
      icases HR with ⟨Hq, -, -⟩
      icases sentAuth_lb γs u.wire.length $$ Hsa with ⟨Hsa, #Hsl⟩
      imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown' Hba Hl] with -
      · iexists u
        iframe Hq
        iexists n, k', u.wire.length, false, L
        iframe Hcnt Hd Hcur' Hlay' Hsa Hown' Hl Hba
        ipureintro
        exact ⟨hpin, ⟨Nat.le_refl _, fun h => nomatch h⟩, seenOk_renew hseen hfact.1 hc⟩
      imodintro
      iright
      iright
      iexists k', u.wire.length
      iframe Hrec' Hcur Hbill Hfuel Hlay' Hsl
    · -- keep: exactly `b` sent, the queue not empty
      have htx : u.tx ≠ [] := fun h => hc (.inr h)
      imod popsCur_update γp k k b b f true $$ [Hcur Hcur'] with ⟨Hcur, Hcur'⟩
      · iframe Hcur Hcur'
      imod Hcl $$ [Ho HL] with -
      · ileft
        iexists tags
        iframe Ho HL
      imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
      · iexists u
        iframe Hq
        iexists n, k, b, true, L
        iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
        ipureintro
        exact ⟨hpin, ⟨hfact.1, fun _ => Or.inl htx⟩, hseen⟩
      imodintro
      iright
      ileft
      iframe Hrec Hcur Hbill
      ipureintro
      omega
  · -- the registry is dead: the era is over
    imod Hcl $$ [] with -
    · iright
      iexact HD
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
    · iexists u
      iframe Hq
      iexists n, k, b, f, L
      iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
      ipureintro
      exact ⟨hpin, hfact, hseen⟩
    imodintro
    ileft
    iframe Hbill
    iapply (show (eraSpec (GF := GF) g).dead ⊢ genDead g from by rw [eraSpec_dead])
    iexact HD

/-! ## The root's steps -/

/-- The root's arms keep the bytes sent, and a queue that was not empty is not empty or has sent
one more byte. -/
theorem uartMove_mono {n : Nat} {u u' : UartState} {os : List DevObs} (hp : UartPinned n u)
    (hm : uartMove .uart0 u u' os) :
    u.wire.length ≤ u'.wire.length ∧ (u.tx ≠ [] → u'.tx ≠ [] ∨ u.wire.length < u'.wire.length) := by
  rcases hm with h | ⟨b, h⟩
  · unfold Uart.txArm Uart.txPop at h
    cases htx : u.tx with
    | nil =>
      rw [htx] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨Nat.le_refl _, fun h' => absurd rfl h'⟩
    | cons c tx' =>
      rw [htx] at h
      simp only [hp.loop, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      refine ⟨by simp, fun _ => .inr (by simp)⟩
  · unfold Uart.rxArm at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨Nat.le_refl _, fun h' => .inl h'⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨Nat.le_refl _, fun h' => .inl h'⟩

/-- The trace predicate's facts after a move of the first UART, from the pinned facts at the
new state: the step permit of `UartPinned.lean` (`stepPermit_pinned`), for the facts alone. -/
theorem toyObsR_uart0_step {h : List Obs} {os : List DevObs} {u u' : UartState} {n : Nat}
    (hs : traceShape h true) (hw : obsWire .uart0 (openSeg h) = u.wire)
    (hok : devObsOk (.uart .uart0) u u' os) (hp' : UartPinned n u') :
    toyObsR (GF := GF) h ∗ (⌜n < 3⌝ ∨ sectorDone) ⊢
      toyObsR (h ++ os.map Obs.dev) ∗ (⌜n < 3⌝ ∨ sectorDone) := by
  obtain ⟨-, hw', -⟩ := hok
  unfold toyObsR toyObsRAt
  iintro ⟨⟨%hep, Hd⟩, #Hk⟩
  have hnew : obsWire .uart0 (openSeg h ++ os.map Obs.dev) <+: toyBytes := by
    rw [obsWire_app, obsWire_map_dev, hw]
    show UartState.wire u ++ devObsOut .uart0 os <+: toyBytes
    rw [← hw']
    exact pinned_wire_prefix hp'
  have hep' : ErasPinned (h ++ os.map Obs.dev) := erasPinned_io _ hs (isIo_map_dev os) hep hnew
  iframe Hk
  isplitr
  · ipureintro; exact hep'
  by_cases ht : thirdSent (h ++ os.map Obs.dev)
  · iright
    rcases (thirdSent_append h _).mp ht with ho | hn
    · icases Hd with (%hn | #Hd)
      · exact absurd ho hn
      · iexact Hd
    · have hn' : thirdByte ∈ UartState.wire u' := by
        rw [hw']
        rw [obsWire_map_dev] at hn
        exact List.mem_append_right _ hn
      icases Hk with (%hk | #Hk)
      · exact absurd hk (pinned_third hp' hn')
      · unfold sectorDone; iexact Hk
  · ileft; ipureintro; exact ht

/-- A step with no event is faithful to its events. -/
theorem devObsOk_uart0_nil (s : UartState) : devObsOk (.uart .uart0) s s [] := by
  unfold devObsOk
  refine ⟨(fun o ho => nomatch ho), ?_, ?_⟩
  · show UartState.wire s = UartState.wire s ++ []
    rw [List.append_nil]
  · show UartState.recvd s = UartState.recvd s ++ []
    rw [List.append_nil]

/-- The trace invariant is apart from the first UART's invariant and the era's registry. -/
theorem obsN_subset_root (g : Nat) :
    (↑obsN : CoPset) ⊆ (⊤ \ ↑(uartN .uart0)) \ ↑((eraSpec (GF := GF) g).regN) := by
  intro p hp
  refine Std.LawfulSet.mem_diff.mpr ⟨obsN_uartN .uart0 p hp, fun h' => ?_⟩
  exact ndot_ne_disjoint nroot (by decide : "obs" ≠ "eraGroup") p
    ⟨hp, nclose_subseteq (ndot nroot "eraGroup") g p
      (nclose_subseteq (eraGroupN g) "reg" p h')⟩

/-- **One step of the root**, at the toy's instance of era `E` at the root's thread `j`, the
counts `c` and the bill `B`.  The step's accessor opens the first UART's invariant, the era's
registry and the trace invariant, joins the invariant's quarter of the mirror with the link's,
and after the step splits it back, keeps the link (`toyLink_move`), the trace predicate
(`toyObsR_uart0_step`), the pinned facts, the counter of the bytes sent and the record of the
root's promise.  The caller sees the step at the state `u` with the record's facts, says who pays
it and names its witnesses, and after the step gets its half of the record back and a receipt of
the bytes sent. -/
theorem root_step (γ γp γs γl γb : GName) (E : EraGS) (g : Nat) (j : ThreadId)
    (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred)
    (c : Fairness.Idx → Nat) (B : OblIds) (m : DevProg (.uart .uart0))
    (hm : LocalHead rootTask m)
    (hmv : ∀ s os m' s', LocalStep (.uart .uart0) rootTask m s os m' s' →
      (s' = s ∧ os = []) ∨ uartMove .uart0 s s' os)
    (k : OblId) (b : Nat) (f : Bool) :
    uartLinkInv (GF := GF) γ γp γs γl γb E j ∗
      Lantana.CrashRegistry.registry (eraSpec g) E.regNames ∗
      genCertAt0 g E ∗ obsInv ∗ popsCur γp k b f ∗
      (∀ (os : List DevObs) (m' : DevProg (.uart .uart0)) (u u' : UartState),
        ⌜LocalStep (.uart .uart0) rootTask m u os m' u' ∧ (∃ n, UartPinned n u) ∧
          b ≤ u.wire.length ∧ (f = true → u.tx ≠ [] ∨ b < u.wire.length)⌝ ={∅}=∗
        (⌜DevBelow m' m⌝ ∨ Lantana.Obl.fuels B ℵ) ∗ ∃ (R : OblIds) (Rf : Lantana.FairWitIds),
          Lantana.Wit.layers R ∗ Lantana.Fair.witnesses Rf ∗
          ∀ mv, ⌜DevMoves j (.uart .uart0) rootTask m m' mv⌝ -∗ Lantana.Wit.creds R -∗
            Lantana.Fair.outcomes mv Rf -∗
            Lantana.Fair.countsOn (thOwns j)
              (fun f => c f + (mv f).grants) -∗
            ▷ (popsCur γp k b f -∗ sentLb γs u'.wire.length -∗ |={⊤}=>
              Lantana.Fair.countsOn (thOwns j)
                (fun f => c f + (mv f).grants) ∗
              @wpDevAt GF (toyI E g j) j (fun f => c f + (mv f).grants) B (.uart .uart0)
                rootTask m'))
    ⊢ @wpDevAt GF (toyI E g j) j c B (.uart .uart0) rootTask m := by
  letI : MachGS GF := toyI E g j
  have hN := eraGroupN_subset_diff_uartN g
  iintro ⟨#Hinv, #Hreg, #Hcert, #Hoinv, Hcur, Hcl⟩
  iapply wpDevAt_localD j c B (.uart .uart0) rootTask m hm
  iintro %h Ha
  unfold uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n, %k₁, %b₁, %f₁, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown, Hba,
    Hl, %hseen⟩
  ihave %hag := popsCur_agree γp k k₁ b b₁ f f₁ $$ [Hcur Hcur']
  · iframe Hcur Hcur'
  obtain ⟨rfl, rfl, rfl⟩ := hag
  imod Lantana.CrashRegistry.registry_acc ((eraSpec (GF := GF) g).regN_subset hN) $$ Hreg
    with ⟨H, Hrc⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  rotate_left
  · iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro -
    ileft
    iapply (show (eraSpec (GF := GF) g).dead ⊢ genDead (genId (GF := GF)) from by
      rw [eraSpec_dead]; exact .rfl)
    iexact HD
  ihave HL := (show (eraSpec (GF := GF) g).link tags ⊢ toyLink g tags from .rfl) $$ HL
  unfold genCertAt0
  icases Hcert with ⟨-, -, #HregE⟩
  icases toyLink_uart $$ [HregE HL] with ⟨%ul, Hul, %hcov, Hback⟩
  · iframe HregE HL
  unfold obsInv
  rw [heq]
  imod (inv_acc_timeless (N := obsN) (P := toyObsPred (GF := GF)) (obsN_subset_root g)) $$ Hoinv
    with ⟨HP, Hclose₂⟩
  icases devShare_join $$ [Hq Hul] with ⟨%he, Hfrag⟩
  · iframe Hq Hul
  subst he
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iright
  iexists u
  iframe Hfrag
  iintro %os %m' %u' %⟨hls, hfo⟩
  imod Hcl $$ %os %m' %u %u' %⟨hls, ⟨n, hpin⟩, hfact⟩ with ⟨Hpay, %R, %Rf, HRw, HRf, Hcl⟩
  imodintro
  iframe Hpay
  iexists R, Rf
  iframe HRw HRf
  iintro %mv %hdm HW HO Hcnt'
  ispecialize Hcl $$ %mv %hdm HW HO Hcnt'
  inext
  iintro - Hfrag
  imod Hmask
  icases devShare_split $$ Hfrag with ⟨Hq, Hul⟩
  obtain ⟨hsh, -, ds, hds, hwire, -⟩ := hfo
  have hw : obsWire .uart0 (openSeg h) = u.wire := by
    rw [hwire .uart0]
    show UartState.wire (ds.st (.uart .uart0)) = u.wire
    rw [hds]
  -- the new state's facts, the trace predicate and the history
  rcases hmv u os m' u' hls with ⟨hu, hos⟩ | hmove
  · -- the state does not move
    subst hos
    subst hu
    rw [List.map_nil, List.append_nil]
    imod Hclose₂ $$ [HP] with -
    · iexact HP
    ihave HL := Hback $$ %_ Hul %hcov
    ihave HL := (show toyLink g tags ⊢ (eraSpec (GF := GF) g).link tags from .rfl) $$ HL
    imod Hrc $$ [Ho HL] with -
    · ileft
      iexists tags
      iframe Ho HL
    icases sentAuth_lb γs _ $$ Hsa with ⟨Hsa, #Hsl⟩
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
    · iexists _
      iframe Hq
      iexists n, k, b, f, L
      iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
      ipureintro
      exact ⟨hpin, hfact, hseen⟩
    imod Hcl $$ Hcur Hsl with ⟨Hcnt', Hwp⟩
    imodintro
    iframe Ha Hcnt' Hwp
  · -- the state moves by one of the root's arms
    have hp' := pinned_move hpin hmove
    obtain ⟨hmono, hq⟩ := uartMove_mono hpin hmove
    have hok : devObsOk (.uart .uart0) u u' os := by
      rcases hls with ⟨-, -, -, hu, hos⟩ | ⟨k', -, v, -, hu, hos⟩ |
          ⟨g', k', -, ⟨-, hok, -⟩ | ⟨-, -, hu, hos⟩⟩
      · subst hu hos; exact devObsOk_uart0_nil _
      · subst hu hos; exact devObsOk_uart0_nil _
      · exact hok
      · subst hu hos; exact devObsOk_uart0_nil _
    unfold toyObsPred obsLedger
    icases HP with ⟨%h', Hfr, HO⟩
    ihave %hh := obsAgree h h' $$ [Ha Hfr]
    · iframe Ha Hfr
    subst hh
    icases toyObsR_uart0_step hsh hw hok hp' $$ [HO Hd] with ⟨HO, Hd⟩
    · iframe HO Hd
    imod obsUpdate h (h ++ os.map Obs.dev) (List.prefix_append _ _) $$ [Ha Hfr] with ⟨Ha, Hfr⟩
    · iframe Ha Hfr
    imod Hclose₂ $$ [Hfr HO] with -
    · iexists (h ++ os.map Obs.dev)
      iframe Hfr HO
    ihave HL := Hback $$ %u' Hul %(covered_move hmove hcov)
    ihave HL := (show toyLink g tags ⊢ (eraSpec (GF := GF) g).link tags from .rfl) $$ HL
    imod Hrc $$ [Ho HL] with -
    · ileft
      iexists tags
      iframe Ho HL
    imod sentAuth_update γs u.wire.length u'.wire.length hmono $$ Hsa with Hsa
    icases sentAuth_lb γs u'.wire.length $$ Hsa with ⟨Hsa, #Hsl⟩
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
    · iexists u'
      iframe Hq
      iexists n, k, b, f, L
      iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
      ipureintro
      have hkeep : u.tx ≠ [] ∨ b < u.wire.length → u'.tx ≠ [] ∨ b < u'.wire.length := by
        rintro (htx | hlt)
        · rcases hq htx with h1 | h1
          · exact .inl h1
          · exact .inr (Nat.lt_of_le_of_lt hfact.1 h1)
        · exact .inr (Nat.lt_of_lt_of_le hlt hmono)
      refine ⟨hp', ⟨Nat.le_trans hfact.1 hmono, fun hf => hkeep (hfact.2 hf)⟩, fun p hp => ?_⟩
      rcases hseen p hp with ⟨h1, h2⟩ | h1
      · exact .inl ⟨h1, hkeep h2⟩
      · exact .inr h1
    imod Hcl $$ Hcur Hsl with ⟨Hcnt', Hwp⟩
    imodintro
    iframe Ha Hcnt' Hwp

end inv

end toy

/-! ## The root's program -/

/-- The transmit arm's step. -/
def txNode : DevProg (.uart .uart0) := .op (.step (Uart.txArm .uart0)) .pure

/-- The receive arm's step at the byte `b`. -/
def rxStep (b : BitVec 8) : DevProg (.uart .uart0) := .op (.step (Uart.rxArm .uart0 b)) .pure

/-- The receive arm: choose a byte, then take it. -/
def rxNode : DevProg (.uart .uart0) := .op .choose (fun r => rxStep (BitVec.ofNat 8 r))

/-- The body's continuation at the answer `v`: the transmit arm, the receive arm, or nothing. -/
def bodyK (v : Nat) : DevProg (.uart .uart0) :=
  if v % 3 = 0 then txNode else if v % 3 = 1 then rxNode else .pure ()

theorem body_eq : (devSig (.uart .uart0)).body = .op .choose bodyK := rfl

theorem uart0_arm0 : Fairness.Spec.declaredArms[0]? =
    some ⟨.uart .uart0, .op .choose bodyK, 3, 0⟩ := rfl

theorem txNode_ne_rxNode : txNode ≠ rxNode := by
  intro h
  cases h

theorem txNode_ne_pure : txNode ≠ .pure () := by
  intro h
  cases h

theorem bodyK_ne_rxNode : DevM.op DevOp.choose bodyK ≠ rxNode := by
  intro h
  unfold rxNode at h
  injection h with _ h2
  have h3 := congrFun h2 0
  simp only [bodyK, txNode, rxStep] at h3
  injection h3 with h4
  injection h4 with h5
  have h6 := congrFun h5 Uart.reset
  simp [Uart.txArm, Uart.txPop, Uart.rxArm, Uart.reset, Uart.fifoDepth] at h6

/-- A transmit arm with a byte queued sends it. -/
theorem txArm_sends {n : Nat} {u u' : UartState} {os : List DevObs} (hp : UartPinned n u)
    (h : Uart.txArm .uart0 u = some (u', os)) (hq : u.tx ≠ []) :
    u.wire.length < u'.wire.length := by
  unfold Uart.txArm Uart.txPop at h
  cases htx : u.tx with
  | nil => exact absurd htx hq
  | cons c tx' =>
    rw [htx] at h
    simp only [hp.loop, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp

/-- A step that grants nothing keeps the counts. -/
theorem counts_of_ungranted {c : Fairness.Idx → Nat}
    {mv : Fairness.Idx → Lantana.Fairness.FairnessAssumption.CounterMove}
    (h : ∀ f, mv f ≠ .reset) : (fun f => c f + (mv f).grants) = c := by
  funext f
  cases hf : mv f with
  | reset => exact absurd hf (h f)
  | drop => rfl
  | stay => rfl

/-- The transmit arm always answers, faithfully (as `Port.txArm_faithful` of the liveness
gates, which this file does not import). -/
theorem txArm_ok (u : UartState) :
    ∃ u' os, Uart.txArm .uart0 u = some (u', os) ∧ devObsOk (.uart .uart0) u u' os := by
  unfold Uart.txArm
  split
  · exact ⟨u, [], rfl, devObsOk_uart0_nil u⟩
  · rename_i b u'' hpop
    refine ⟨u'', _, rfl, ?_⟩
    unfold Uart.txPop at hpop
    split at hpop
    · cases hpop
    · rename_i b' tx' htx
      simp only [Option.some.injEq, Prod.mk.injEq] at hpop
      obtain ⟨rfl, rfl⟩ := hpop
      by_cases hl : Uart.loopback u = true
      · simp [devObsOk, devObsOut, devObsIns, hl, Uart.recv]
      · simp [devObsOk, devObsOut, devObsIns, hl, DevObs.port]

/-- The receive arm always answers, faithfully. -/
theorem rxArm_ok (b : BitVec 8) (u : UartState) :
    ∃ u' os, Uart.rxArm .uart0 b u = some (u', os) ∧ devObsOk (.uart .uart0) u u' os := by
  unfold Uart.rxArm
  split
  · refine ⟨_, _, rfl, ?_⟩
    simp [devObsOk, devObsOut, devObsIns, DevObs.port, Uart.accept, Uart.recv]
  · exact ⟨u, [], rfl, devObsOk_uart0_nil u⟩

/-- The root's restart: to the body, with nothing moved. -/
theorem localStep_pure {u u' : UartState} {os : List DevObs} {m' : DevProg (.uart .uart0)}
    (h : LocalStep (.uart .uart0) rootTask (.pure ()) u os m' u') :
    m' = .op .choose bodyK ∧ u' = u ∧ os = [] := by
  rcases h with ⟨-, -, h1, h2, h3⟩ | ⟨k, hk, -⟩ | ⟨g, k, hk, -⟩
  · exact ⟨h1, h2, h3⟩
  · cases hk
  · cases hk

/-- A choice: to one of its continuations, with nothing moved. -/
theorem localStep_choose {k : Nat → DevProg (.uart .uart0)} {u u' : UartState}
    {os : List DevObs} {m' : DevProg (.uart .uart0)}
    (h : LocalStep (.uart .uart0) rootTask (.op .choose k) u os m' u') :
    ∃ v, m' = k v ∧ u' = u ∧ os = [] := by
  rcases h with ⟨-, hk, -⟩ | ⟨k', hk, v, h1, h2, h3⟩ | ⟨g, k', hk, -⟩
  · cases hk
  · injection hk with _ hk
    subst hk
    exact ⟨v, h1, h2, h3⟩
  · injection hk with hk
    cases hk

/-- A step that always answers faithfully: its answer, then the restart. -/
theorem localStep_step {g : UartState → Option (UartState × List DevObs)}
    (hg : ∀ u, ∃ u' os, g u = some (u', os) ∧ devObsOk (.uart .uart0) u u' os)
    {u u' : UartState} {os : List DevObs} {m' : DevProg (.uart .uart0)}
    (h : LocalStep (.uart .uart0) rootTask (.op (.step g) .pure) u os m' u') :
    m' = .pure () ∧ g u = some (u', os) := by
  rcases h with ⟨-, hk, -⟩ | ⟨k', hk, -⟩ | ⟨g', k', hk, ⟨hgs, -, h3⟩ | ⟨hb, -⟩⟩
  · cases hk
  · injection hk with hk
    cases hk
  · injection hk with hk1 hk2
    injection hk1 with hk1
    subst hk1
    subst hk2
    exact ⟨h3, hgs⟩
  · injection hk with hk1 hk2
    injection hk1 with hk1
    subst hk1
    obtain ⟨u'', os', hs, hok⟩ := hg u
    exact absurd hok (hb u'' os' hs)

/-! ## The root's loop -/

section loop
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Lantana.Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)]

attribute [local instance] toyGroupInst toyRegG

/-- The package of a witness of the transmit arm for the promise `k`: one large unit of `k` at
layer 0 for each credit. -/
abbrev rootPkg (k : OblId) : OblMap (Lantana.Layer × Lantana.Measure) :=
  (∅ : OblMap (Lantana.Layer × Lantana.Measure)).insert k (0, ℵ)

/-- A credit's release of the package is one large unit of `k`. -/
theorem rootPkg_release (k : OblId) :
    ([∗map] k' ↦ lm ∈ rootPkg k, Lantana.Obl.fuel (GF := GF) k' lm.1 lm.2) ⊢
      Lantana.Obl.fuel k 0 ℵ := by
  unfold rootPkg
  rw [Lantana.OblMap.insert_eq]
  refine (BigSepM.bigSepM_insert (get?_empty k)).1.trans ?_
  iintro ⟨H, -⟩
  iexact H

/-- One large unit of `k` pays a step at the bill `{k}`. -/
theorem fuels_of_unit (k : OblId) :
    Lantana.Obl.fuel (GF := GF) k 0 ℵ ⊢ Lantana.Obl.fuels {k} ℵ := by
  unfold Lantana.Obl.fuels
  iintro H
  iapply BigSepS.bigSepS_singleton.mpr
  iexists 0
  iexact H

/-- The persistent context of the root: the first UART's invariant, the era's registry, its
certificate and the trace invariant. -/
def rootCtx (γ γp γs γl γb : GName) (E : EraGS) (g : Nat) (j : ThreadId) : IProp GF :=
  iprop(uartLinkInv γ γp γs γl γb E j ∗ Lantana.CrashRegistry.registry (eraSpec g) E.regNames ∗
    genCertAt0 g E ∗ obsInv)

instance rootCtx_persistent (γ γp γs γl γb : GName) (E : EraGS) (g : Nat) (j : ThreadId) :
    Persistent (rootCtx (GF := GF) γ γp γs γl γb E g j) := by
  unfold rootCtx; infer_instance

/-- What pays the root's next restart under its promise `k`, `pops b`, at the counts `c`: a
witness of the transmit arm allocated at its count, with its package for `k`, and a large unit of
`k` or a credit of the witness; or more than `b` bytes sent, so that the front renews. -/
def rootPay (γs : GName) (j : ThreadId) (c : Fairness.Idx → Nat) (k : OblId) (b : Nat) :
    IProp GF :=
  iprop((∃ (kw : Lantana.FairWitId) (α : Lantana.Fuel) (e : Nat), ⌜c (.arm j 0) = e⌝ ∗
      Lantana.Fair.wit kw (Fairness.Idx.arm j 0) e ∗ Lantana.Fair.fuels kw α (rootPkg k) ∗
      (Lantana.Obl.fuel k 0 ℵ ∨ Lantana.Fair.cred kw 1)) ∨
    (∃ n, sentLb γs n ∗ ⌜b < n⌝))

/-- The root at its restart, at every counts and promise: the statement of its loop. -/
def rootIH (γp γs : GName) (E : EraGS) (g : Nat) (j : ThreadId) : IProp GF :=
  iprop(∀ (c : Fairness.Idx → Nat) (k : OblId) (b : Nat) (f : Bool),
    rootRec E.regNames g j k b -∗ popsCur γp k b f -∗ sentLb γs b -∗ rootPay γs j c k b -∗
      @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask (.pure ()))

/-- The transmit arm's assumption is one the root's thread owns. -/
theorem thOwns_arm (j : ThreadId) : thOwns j (Fairness.Idx.arm j 0) := ⟨rfl, nofun⟩

variable (γ γp γs γl γb : GName) (E : EraGS) (g : Nat) (j : ThreadId)
  (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred)
include heq

/-- **An arm's step, then the restart**: a guarded update that always answers faithfully and moves
by one of the root's arms, at the counts `c`, back to the loop with what the caller makes of the
step's facts and the receipt of the bytes sent after it. -/
theorem root_toRestart (st : UartState → Option (UartState × List DevObs))
    (hst : ∀ u, ∃ u' os, st u = some (u', os) ∧ devObsOk (.uart .uart0) u u' os)
    (hmove : ∀ u u' os, st u = some (u', os) → uartMove .uart0 u u' os)
    (c : Fairness.Idx → Nat) (k : OblId) (b : Nat) (f : Bool) :
    rootCtx γ γp γs γl γb E g j ∗ □ rootIH γp γs E g j ∗ rootRec E.regNames g j k b ∗
      popsCur γp k b f ∗ sentLb γs b ∗
      (∀ (n : Nat) (u u' : UartState) (os : List DevObs),
        ⌜st u = some (u', os) ∧ UartPinned n u ∧ b ≤ u.wire.length ∧
          (f = true → u.tx ≠ [] ∨ b < u.wire.length)⌝ -∗
        sentLb γs u'.wire.length -∗ rootPay γs j c k b) ⊢
    @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask (.op (.step st) .pure) := by
  letI : MachGS GF := toyI E g j
  iintro ⟨#Hctx, #IH, Hrec, Hcur, #Hsl, Hk⟩
  unfold rootCtx
  icases Hctx with ⟨#Hinv, #Hreg, #Hcert, #Hoinv⟩
  iapply root_step γ γp γs γl γb E g j heq c {k} (.op (.step st) .pure) (.inr (.inr ⟨st, .pure, rfl⟩))
    (fun s os m' s' h => .inr (hmove s s' os (localStep_step hst h).2)) k b f
  iframe Hinv Hreg Hcert Hoinv Hcur
  iintro %os %m' %u %u' %⟨hls, ⟨n, hpin⟩, hb, hf⟩
  obtain ⟨rfl, hsu⟩ := localStep_step hst hls
  imodintro
  isplitr
  · ileft
    ipureintro
    exact DevBelow.op (DevOp.step st) DevM.pure ()
  iexists ∅, ∅
  isplitr
  · iapply Lantana.Wit.layers_empty
  isplitr
  · iapply Lantana.Fair.witnesses_empty
  iintro %mv %hdm - - Hcnt
  rw [counts_of_ungranted (hdm.2 fun _ k' h => by injection h with h; cases h)]
  inext
  iintro Hcur #Hsl'
  imodintro
  iframe Hcnt
  iunfold rootIH at IH
  iapply IH $$ %c %k %b %f Hrec Hcur Hsl
  iapply Hk $$ %n %u %u' %os %⟨hsu, hpin, hb, hf⟩ Hsl'

/-- **The receive arm**, at the counts `c`, holding the witness of the transmit arm at its count,
its package and a credit: the choice of a byte leaves the transmit arm's count alone, and after
the byte's step the credit pays the restart. -/
theorem root_rx (c : Fairness.Idx → Nat) (k : OblId) (b : Nat) (f : Bool)
    (kw : Lantana.FairWitId) (α : Lantana.Fuel) (e : Nat) (he : c (.arm j 0) = e) :
    rootCtx γ γp γs γl γb E g j ∗ □ rootIH γp γs E g j ∗ rootRec E.regNames g j k b ∗
      popsCur γp k b f ∗ sentLb γs b ∗ Lantana.Fair.wit kw (Fairness.Idx.arm j 0) e ∗
      Lantana.Fair.fuels kw α (rootPkg k) ∗ Lantana.Fair.cred kw 1 ⊢
    @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask rxNode := by
  letI : MachGS GF := toyI E g j
  iintro ⟨#Hctx, #IH, Hrec, Hcur, #Hsl, #Hw, Hfu, Hcr⟩
  ihave #Hc := Hctx
  iunfold rootCtx at Hc
  icases Hc with ⟨#Hinv, #Hreg, #Hcert, #Hoinv⟩
  iapply root_step γ γp γs γl γb E g j heq c {k} rxNode (.inr (.inl ⟨_, rfl⟩))
    (fun s os m' s' h => .inl (by obtain ⟨v, -, h1, h2⟩ := localStep_choose h; exact ⟨h1, h2⟩))
    k b f
  iframe Hinv Hreg Hcert Hoinv Hcur
  iintro %os %m' %u %u' %⟨hls, -, -, -⟩
  obtain ⟨v, rfl, rfl, rfl⟩ := localStep_choose hls
  imodintro
  isplitr
  · ileft
    ipureintro
    exact DevBelow.op DevOp.choose (fun r => rxStep (BitVec.ofNat 8 r)) v
  iexists ∅, ∅
  isplitr
  · iapply Lantana.Wit.layers_empty
  isplitr
  · iapply Lantana.Fair.witnesses_empty
  iintro %mv %hdm - - Hcnt
  obtain ⟨v', -, hcm⟩ := hdm.1 _ rfl rfl
  have hstay : mv (.arm j 0) = .stay := hcm.arm_eq_stay 0 fun m b' h => by
    rw [uart0_arm0] at h
    injection h with h
    injection h with _ h2
    exact bodyK_ne_rxNode h2
  inext
  iintro Hcur #-
  imodintro
  iframe Hcnt
  unfold rxStep
  iapply root_toRestart γ γp γs γl γb E g j heq (Uart.rxArm .uart0 (BitVec.ofNat 8 v)) (rxArm_ok _)
    (fun u u' os h => .inr ⟨_, h⟩) _ k b f
  iframe Hctx IH Hrec Hcur Hsl
  iintro %n %u₁ %u₁' %os₁ - -
  iunfold rootPay
  ileft
  iexists kw, α, e
  iframe Hw Hfu
  isplitr
  · ipureintro
    show c _ + (mv _).grants = e
    rw [hstay]
    exact he
  iright
  iexact Hcr

/-- **The transmit arm**, at the counts `c`: a fresh witness of the transmit arm, the front, and
the arm's step.  A kept promise has seen the queue not empty, so the step sends past `b` and the
next front renews; a renewed one keeps a large unit for the restart and puts the rest in the
witness's package. -/
theorem root_tx (c : Fairness.Idx → Nat) (k : OblId) (b : Nat) (f : Bool) :
    rootCtx γ γp γs γl γb E g j ∗ □ rootIH γp γs E g j ∗ rootRec E.regNames g j k b ∗
      popsCur γp k b f ∗ sentLb γs b ⊢
    @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask txNode := by
  letI : MachGS GF := toyI E g j
  iintro ⟨#Hctx, #IH, Hrec, Hcur, #Hsl⟩
  ihave #Hc := Hctx
  iunfold rootCtx at Hc
  icases Hc with ⟨#Hinv, #Hreg, #Hcert, #Hoinv⟩
  iapply wpDevAt_wit_allocD (thOwns_arm j)
  iintro %kw #Hw
  iapply wpDevAt_mupdD
  iintro Hbill
  imod root_front γ γp γs γl γb E g j k b f b $$ [Hrec Hcur Hbill] with
    (⟨#HD, Hbill⟩ | ⟨Hrec, Hcur, Hbill, -⟩ | ⟨%k', %w, Hrec, Hcur, Hbill, Hfuel, #Hlay, #Hsl'⟩)
  · iframe Hinv Hreg Hcert Hrec Hcur Hbill Hsl
  · -- the era is over
    imodintro
    iexists {k}
    iframe Hbill
    ihave HD := (show genDead g ⊢ genDead (genId (GF := GF)) from .rfl) $$ HD
    ihave H := wpDevAt_dead (GF := GF) (.uart .uart0) rootTask txNode $$ HD
    iapply H
  · -- kept: the step sends past `b`
    imodintro
    iexists {k}
    iframe Hbill
    unfold txNode
    iapply root_toRestart γ γp γs γl γb E g j heq (Uart.txArm .uart0) txArm_ok
      (fun u u' os h => .inl h) c k b true
    iframe Hctx IH Hrec Hcur Hsl
    iintro %n %u %u' %os %⟨hsu, hpin, hb, hf⟩ #Hsl''
    iunfold rootPay
    iright
    iexists u'.wire.length
    iframe Hsl''
    ipureintro
    rcases hf rfl with htx | hlt
    · exact Nat.lt_of_le_of_lt hb (txArm_sends hpin hsu htx)
    · exact Nat.lt_of_lt_of_le hlt (uartMove_mono hpin (.inl hsu)).1
  · -- renewed: the fresh witness's package
    icases Lantana.Fair.fuels_init _ _ _ $$ Hw with ⟨%α, Hfu⟩
    icases (Lantana.Obl.fuel_add k' 0 ℵ (ℵ * ▽)).1 $$ Hfuel with ⟨Hunit, Hpk⟩
    imod Lantana.Fair.fuels_add kw α ∅ k' 0 ℵ $$ Hfu Hpk with Hfu
    imodintro
    iexists {k'}
    iframe Hbill
    unfold txNode
    iapply root_toRestart γ γp γs γl γb E g j heq (Uart.txArm .uart0) txArm_ok
      (fun u u' os h => .inl h) c k' w false
    iframe Hctx IH Hrec Hcur Hsl'
    iintro %n %u %u' %os - -
    iunfold rootPay
    ileft
    iexists kw, α, c (.arm j 0)
    iframe Hw Hfu
    isplitr
    · ipureintro
      rfl
    ileft
    iexact Hunit

/-- **The body's choice**, at the counts `c`, holding the witness of the transmit arm at its
count and its package: the transmit arm is granted and taken, or refused, which gives the witness
a credit for the receive arm or the restart. -/
theorem root_choose (c : Fairness.Idx → Nat) (k : OblId) (b : Nat) (f : Bool)
    (kw : Lantana.FairWitId) (α : Lantana.Fuel) (e : Nat) (he : c (.arm j 0) = e) :
    rootCtx γ γp γs γl γb E g j ∗ □ rootIH γp γs E g j ∗ rootRec E.regNames g j k b ∗
      popsCur γp k b f ∗ sentLb γs b ∗ Lantana.Fair.wit kw (Fairness.Idx.arm j 0) e ∗
      Lantana.Fair.fuels kw α (rootPkg k) ⊢
    @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask (.op .choose bodyK) := by
  letI : MachGS GF := toyI E g j
  iintro ⟨#Hctx, #IH, Hrec, Hcur, #Hsl, #Hw, Hfu⟩
  ihave #Hc := Hctx
  iunfold rootCtx at Hc
  icases Hc with ⟨#Hinv, #Hreg, #Hcert, #Hoinv⟩
  iapply root_step γ γp γs γl γb E g j heq c {k} (.op .choose bodyK) (.inr (.inl ⟨_, rfl⟩))
    (fun s os m' s' h => .inl (by obtain ⟨v, -, h1, h2⟩ := localStep_choose h; exact ⟨h1, h2⟩))
    k b f
  iframe Hinv Hreg Hcert Hoinv Hcur
  iintro %os %m' %u %u' %⟨hls, -, -, -⟩
  obtain ⟨v, rfl, rfl, rfl⟩ := localStep_choose hls
  imodintro
  isplitr
  · ileft
    ipureintro
    exact DevBelow.op DevOp.choose _ v
  iexists ∅, {kw}
  isplitr
  · iapply Lantana.Wit.layers_empty
  isplitr
  · iapply Lantana.Fair.witnesses_singleton $$ Hw
  iintro %mv %hdm - HO Hcnt
  obtain ⟨v', hv', hcm⟩ := hdm.1 _ rfl rfl
  rw [hv']
  by_cases h0 : v' % 3 = 0
  · -- granted: the transmit arm
    rw [show bodyK v' = txNode by simp [bodyK, h0]]
    inext
    iintro Hcur #-
    imodintro
    iframe Hcnt
    iapply root_tx γ γp γs γl γb E g j heq _ k b f
    iframe Hctx IH Hrec Hcur Hsl
  · -- refused: a credit
    have hdrop : mv (.arm j 0) = .drop := hcm.arm_eq_drop 0 3 0 uart0_arm0 fun ⟨v'', h1, h2⟩ => by
      rw [show bodyK v'' = txNode by simp [bodyK, h1]] at h2
      by_cases h1' : v' % 3 = 1
      · rw [show bodyK v' = rxNode by simp [bodyK, h1']] at h2
        exact txNode_ne_rxNode h2
      · rw [show bodyK v' = .pure () by simp [bodyK, h0, h1']] at h2
        exact txNode_ne_pure h2
    have he' : (fun f => c f + (mv f).grants) (Fairness.Idx.arm j 0) = e := by
      show c _ + (mv _).grants = e
      rw [hdrop]
      exact he
    ihave HO := Lantana.Fair.outcomes_singleton mv kw (Fairness.Idx.arm j 0) e $$ Hw HO
    rw [hdrop]
    icases Lantana.Fair.countsOn_outcome_drop (c := fun f => c f + (mv f).grants)
      (thOwns_arm j) he' kw $$ [Hcnt HO]
      with ⟨Hcnt, Hcr⟩
    · iframe Hcnt HO
    inext
    iintro Hcur #-
    imodintro
    iframe Hcnt
    by_cases h1 : v' % 3 = 1
    · rw [show bodyK v' = rxNode by simp [bodyK, h1]]
      iapply root_rx γ γp γs γl γb E g j heq _ k b f kw α e he'
      iframe Hctx IH Hrec Hcur Hsl Hw Hfu Hcr
    · rw [show bodyK v' = .pure () by simp [bodyK, h0, h1]]
      iunfold rootIH at IH
      iapply IH $$ %_ %k %b %f Hrec Hcur Hsl
      iunfold rootPay
      ileft
      iexists kw, α, e
      iframe Hw Hfu
      isplitr
      · ipureintro
        exact he'
      iright
      iexact Hcr

/-- **The restart**, paid by a large unit, holding the witness of the transmit arm at its count
and its package; the loop's statement, under a later, holds after the step. -/
theorem root_restart (c : Fairness.Idx → Nat) (k : OblId) (b : Nat) (f : Bool)
    (kw : Lantana.FairWitId) (α : Lantana.Fuel) (e : Nat) (he : c (.arm j 0) = e) :
    rootCtx γ γp γs γl γb E g j ∗ □ ▷ rootIH γp γs E g j ∗ rootRec E.regNames g j k b ∗
      popsCur γp k b f ∗ sentLb γs b ∗ Lantana.Fair.wit kw (Fairness.Idx.arm j 0) e ∗
      Lantana.Fair.fuels kw α (rootPkg k) ∗ Lantana.Obl.fuel k 0 ℵ ⊢
    @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask (.pure ()) := by
  letI : MachGS GF := toyI E g j
  iintro ⟨#Hctx, #IH, Hrec, Hcur, #Hsl, #Hw, Hfu, Hunit⟩
  ihave #Hc := Hctx
  iunfold rootCtx at Hc
  icases Hc with ⟨#Hinv, #Hreg, #Hcert, #Hoinv⟩
  iapply root_step γ γp γs γl γb E g j heq c {k} (.pure ()) (.inl ⟨rfl, rfl⟩)
    (fun s os m' s' h => .inl (by obtain ⟨-, h1, h2⟩ := localStep_pure h; exact ⟨h1, h2⟩)) k b f
  iframe Hinv Hreg Hcert Hoinv Hcur
  iintro %os %m' %u %u' %⟨hls, -, -, -⟩
  obtain ⟨rfl, rfl, rfl⟩ := localStep_pure hls
  imodintro
  isplitl [Hunit]
  · iright
    iapply fuels_of_unit $$ Hunit
  iexists ∅, ∅
  isplitr
  · iapply Lantana.Wit.layers_empty
  isplitr
  · iapply Lantana.Fair.witnesses_empty
  iintro %mv %hdm - - Hcnt
  rw [counts_of_ungranted (hdm.2 fun _ k' h => by cases h)]
  inext
  iintro Hcur #-
  imodintro
  iframe Hcnt
  iapply root_choose γ γp γs γl γb E g j heq c k b f kw α e he
  iframe Hctx IH Hrec Hcur Hsl Hw Hfu

/-- **The root keeps its promise for ever**: its loop, by Löb induction at the restart.  The
front renews the promise or keeps it; a kept one is paid by the unit or a credit of the witness,
or cannot be kept, for more than `b` bytes are sent; a renewed one pays with its reserve and puts
the rest in a fresh witness's package. -/
theorem root_loop : rootCtx γ γp γs γl γb E g j ⊢ rootIH (GF := GF) γp γs E g j := by
  letI : MachGS GF := toyI E g j
  iintro #Hctx
  ihave #Hc := Hctx
  iunfold rootCtx at Hc
  icases Hc with ⟨#Hinv, #Hreg, #Hcert, #Hoinv⟩
  iloeb as IH
  iunfold rootIH
  iintro %c %k %b %f Hrec Hcur #Hsl Hpay
  iapply wpDevAt_wit_allocD (thOwns_arm j)
  iintro %kw' #Hw'
  iapply wpDevAt_mupdD
  iintro Hbill
  iunfold rootPay at Hpay
  icases Hpay with (⟨%kw, %α, %e, %he, #Hw, Hfu, Hun⟩ | ⟨%n, #Hn, %hbn⟩)
  · imod root_front γ γp γs γl γb E g j k b f b $$ [Hrec Hcur Hbill] with
      (⟨#HD, Hbill⟩ | ⟨Hrec, Hcur, Hbill, -⟩ | ⟨%k', %w, Hrec, Hcur, Hbill, Hfuel, #Hlay, #Hsl'⟩)
    · iframe Hinv Hreg Hcert Hrec Hcur Hbill Hsl
    · imodintro
      iexists {k}
      iframe Hbill
      ihave HD := (show genDead g ⊢ genDead (genId (GF := GF)) from .rfl) $$ HD
      ihave H := wpDevAt_dead (GF := GF) (.uart .uart0) rootTask (.pure ()) $$ HD
      iapply H
    · -- kept: the unit, or a credit's release of the package
      icases Hun with (Hunit | Hcr)
      · imodintro
        iexists {k}
        iframe Hbill
        iapply root_restart γ γp γs γl γb E g j heq c k b true kw α e he
        iframe Hctx IH Hrec Hcur Hsl Hw Hfu Hunit
      · imod Lantana.Fair.fuels_decr kw α (rootPkg k) $$ Hfu Hcr with ⟨%α₀, -, Hfu, Hrel⟩
        ihave Hunit := rootPkg_release k $$ Hrel
        imodintro
        iexists {k}
        iframe Hbill
        iapply root_restart γ γp γs γl γb E g j heq c k b true kw α₀ e he
        iframe Hctx IH Hrec Hcur Hsl Hw Hfu Hunit
    · -- renewed
      icases Lantana.Fair.fuels_init _ _ _ $$ Hw' with ⟨%α, Hfu'⟩
      icases (Lantana.Obl.fuel_add k' 0 ℵ (ℵ * ▽)).1 $$ Hfuel with ⟨Hunit, Hpk⟩
      imod Lantana.Fair.fuels_add kw' α ∅ k' 0 ℵ $$ Hfu' Hpk with Hfu'
      imodintro
      iexists {k'}
      iframe Hbill
      iapply root_restart γ γp γs γl γb E g j heq c k' w false kw' α _ rfl
      iframe Hctx IH Hrec Hcur Hsl' Hw' Hfu' Hunit
  · imod root_front γ γp γs γl γb E g j k b f n $$ [Hrec Hcur Hbill] with
      (⟨#HD, Hbill⟩ | ⟨Hrec, Hcur, Hbill, %hle⟩ | ⟨%k', %w, Hrec, Hcur, Hbill, Hfuel, #Hlay, #Hsl'⟩)
    · iframe Hinv Hreg Hcert Hrec Hcur Hbill Hn
    · imodintro
      iexists {k}
      iframe Hbill
      ihave HD := (show genDead g ⊢ genDead (genId (GF := GF)) from .rfl) $$ HD
      ihave H := wpDevAt_dead (GF := GF) (.uart .uart0) rootTask (.pure ()) $$ HD
      iapply H
    · -- kept: impossible, more than `b` bytes are sent
      exact absurd hle (Nat.not_le_of_lt hbn)
    · -- renewed
      icases Lantana.Fair.fuels_init _ _ _ $$ Hw' with ⟨%α, Hfu'⟩
      icases (Lantana.Obl.fuel_add k' 0 ℵ (ℵ * ▽)).1 $$ Hfuel with ⟨Hunit, Hpk⟩
      imod Lantana.Fair.fuels_add kw' α ∅ k' 0 ℵ $$ Hfu' Hpk with Hfu'
      imodintro
      iexists {k'}
      iframe Hbill
      iapply root_restart γ γp γs γl γb E g j heq c k' w false kw' α _ rfl
      iframe Hctx IH Hrec Hcur Hsl' Hw' Hfu' Hunit

/-- **The root's start**, at its promise's making: its first restart, at any counts, from the
records of `pops 0` and its reserve `ℵ + ℵ · ▽`, which pays the restart and fills a fresh
witness's package. -/
theorem root_start (c : Fairness.Idx → Nat) (k : OblId) :
    rootCtx γ γp γs γl γb E g j ∗ rootRec E.regNames g j k 0 ∗ popsCur γp k 0 false ∗
      sentLb γs 0 ∗ Lantana.Obl.fuel k 0 (ℵ + ℵ * ▽) ⊢
    @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask (.pure ()) := by
  letI : MachGS GF := toyI E g j
  iintro ⟨#Hctx, Hrec, Hcur, #Hsl, Hfuel⟩
  ihave #IH := root_loop γ γp γs γl γb E g j heq $$ Hctx
  iapply wpDevAt_wit_allocD (thOwns_arm j)
  iintro %kw #Hw
  iapply wpDevAt_mupdD
  iintro Hbill
  icases Lantana.Fair.fuels_init _ _ _ $$ Hw with ⟨%α, Hfu⟩
  icases (Lantana.Obl.fuel_add k 0 ℵ (ℵ * ▽)).1 $$ Hfuel with ⟨Hunit, Hpk⟩
  imod Lantana.Fair.fuels_add kw α ∅ k 0 ℵ $$ Hfu Hpk with Hfu
  imodintro
  iexists {k}
  iframe Hbill
  iunfold rootIH at IH
  iapply IH $$ %c %k %0 %false Hrec Hcur Hsl
  iunfold rootPay
  ileft
  iexists kw, α, c (.arm j 0)
  iframe Hw Hfu
  isplitr
  · ipureintro
    rfl
  ileft
  iexact Hunit

end loop


/-! ## What the waiting primary gets, its stores, and the boot -/

section waiter
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Lantana.Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)]

attribute [local instance] toyGroupInst toyRegG

variable (γ γp γs γl γb : GName) (E : EraGS) (j : ThreadId)

/-- Two halves of the primary's counter agree (`mono_halves_agree` of `DiskReq.lean`, whose
section asks for an era's instance). -/
theorem cnt_agree (n m : Nat) :
    MonoNat.auth_own (GF := GF) γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat m) ⊢ ⌜n = m⌝ := by
  iintro ⟨H1, H2⟩
  ihave %h := MonoNat.auth_own_agree γ _ _ _ _ $$ H1 H2
  have h2 := congrArg MaxNat.toNat h.2
  ipureintro
  simpa using h2

theorem cnt_halves (n : Nat) :
    MonoNat.auth_own (GF := GF) γ (.own 1) (MaxNat.ofNat n) ⊣⊢
      iprop(MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗
        MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n)) := by
  have h := (inferInstance : Fractional (PROP := IProp GF)
    (fun q : Qp => MonoNat.auth_own γ (.own q) (MaxNat.ofNat n))).fractional (1 : Qp).half
      (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- Both halves of the primary's counter move up together. -/
theorem cnt_update (n m : Nat) (h : n ≤ m) :
    MonoNat.auth_own (GF := GF) γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ⊢
      |==> (MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat m) ∗
        MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat m)) := by
  iintro H
  ihave Ha := (cnt_halves γ n).2 $$ H
  imod MonoNat.own_update γ (MaxNat.ofNat n) (MaxNat.ofNat m)
    (by simp only [MaxNat.le_toNat]; omega) $$ Ha with ⟨Ha, -⟩
  icases (cnt_halves γ m).1 $$ Ha with ⟨H1, H2⟩
  imodintro
  iframe H1 H2

/-- A pinned state holds the primary's count of bytes, sent or queued. -/
theorem pinned_count {n : Nat} {u : UartState} (hp : UartPinned n u) :
    u.wire.length + u.tx.length = n := by
  have h := congrArg List.length hp.bytes
  rw [List.length_append, List.length_take] at h
  have : toyBytes.length = 3 := rfl
  have := hp.le
  omega

/-- A store to the transmit register at a pinned state queues the byte and leaves the wire. -/
theorem pinned_write_shape {n : Nat} {u u' : UartState} {w : BitVec (8 * 1)}
    (hp : UartPinned n u) (hw : Uart.writeN u 0 1 w = some u') :
    u'.wire = u.wire ∧ u'.tx ≠ [] := by
  have htx := pinned_tx_length hp
  unfold Uart.writeN Uart.write at hw
  simp only [true_or, ite_true, hp.dlab, Bool.false_eq_true, ite_false, htx,
    Option.some.injEq] at hw
  rw [← hw]
  exact ⟨rfl, by simp⟩

/-- At a pinned state the store to the transmit register answers. -/
theorem pinned_write_some {n : Nat} {u : UartState} (hp : UartPinned n u) (w : BitVec (8 * 1)) :
    (Uart.writeN u 0 1 w).isSome := by
  have htx := pinned_tx_length hp
  unfold Uart.writeN Uart.write
  simp only [true_or, ite_true, hp.dlab, Bool.false_eq_true, ite_false, htx, Option.isSome_some]

/-- **What a waiter sees.**  The primary, with its half of the counter at `n`, a byte `jb` it has
stored (`jb < n`) and a lower bound `x` of the current bound, opens the invariant: more than `jb`
bytes are sent, or it sees the current promise `k`, `pops b`, with `x ≤ b ≤ jb` and its layer, 0,
to name as a witness.  The queue is not empty then, so the promise is recorded as seen. -/
theorem uart_peek (n jb x : Nat) (hj : jb < n) :
    uartLinkInv (GF := GF) γ γp γs γl γb E j ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗ boundLb γb x ⊢
    |={⊤}=> MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗
      ((∃ w, ⌜jb < w⌝ ∗ sentLb γs w) ∨
        ∃ (i : Nat) (k : OblId) (b : Nat), ⌜x ≤ b ∧ b ≤ jb⌝ ∗ Lantana.Wit.layer k 0 ∗
          popsSeen γl i k b) := by
  iintro ⟨#Hinv, Hc, #Hx⟩
  unfold uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n', %k, %b, %f, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown, Hba,
    Hl, %hseen⟩
  ihave %hn := cnt_agree γ n n' $$ [Hc Hcnt]
  · iframe Hc Hcnt
  subst hn
  ihave %hxb := boundAuth_lb_le γb b x $$ [Hba Hx]
  · iframe Hba Hx
  by_cases hs : jb < u.wire.length
  · icases sentAuth_lb γs u.wire.length $$ Hsa with ⟨Hsa, #Hsl⟩
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
    · iexists u
      iframe Hq
      iexists n, k, b, f, L
      iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
      ipureintro
      exact ⟨hpin, hfact, hseen⟩
    imodintro
    iframe Hc
    ileft
    iexists u.wire.length
    iframe Hsl
    ipureintro
    exact hs
  · have htx : u.tx ≠ [] := by
      intro h
      have := pinned_count hpin
      rw [h, List.length_nil] at this
      omega
    imod MonoList.auth_own_update_app γl [((k, b) : OblId × Nat)] $$ Hl with ⟨Hl, #Hlb⟩
    ihave #Hseen := MonoList.idx_own_get γl L.length ((k, b) : OblId × Nat) (by simp) $$ Hlb
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
    · iexists u
      iframe Hq
      iexists n, k, b, f, L ++ [((k, b) : OblId × Nat)]
      iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
      ipureintro
      refine ⟨hpin, hfact, fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact hseen p hp
      · rw [List.mem_singleton.mp hp]
        exact .inl ⟨rfl, .inl htx⟩
    imodintro
    iframe Hc
    iright
    iexists L.length, k, b
    iframe Hlay
    isplitr
    · ipureintro
      exact ⟨hxb, by omega⟩
    unfold popsSeen
    iexact Hseen

/-- **A seen promise found discharged**: the current bound has passed its bound, or the era is
over.  The current promise's record is the invariant's, so the discharged one is not current. -/
theorem uart_seen_discharged (g : Nat) (i : Nat) (k : OblId) (b : Nat) :
    uartLinkInv (GF := GF) γ γp γs γl γb E j ∗
      Lantana.CrashRegistry.registry (eraSpec g) E.regNames ∗ popsSeen γl i k b ∗
      Lantana.Obl.discharged k ⊢
    |={⊤}=> (genDead g ∨ ∃ b', ⌜b < b'⌝ ∗ boundLb γb b') := by
  have hN := eraGroupN_subset_diff_uartN g
  iintro ⟨#Hinv, #Hreg, #Hseen, #Hdis⟩
  unfold uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n, %k₁, %b₁, %f, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown, Hba,
    Hl, %hseen⟩
  imod Lantana.CrashRegistry.registry_acc ((eraSpec (GF := GF) g).regN_subset hN) $$ Hreg
    with ⟨H, Hcl⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · unfold popsSeen
    ihave %hL := MonoList.auth_idx_lookup γl _ L i ((k, b) : OblId × Nat) $$ Hl Hseen
    by_cases hk : k = k₁
    · subst hk
      iexfalso
      iapply Lantana.CrashRegistry.own_discharged_false $$ Ho Hown Hdis
    · have hlt : b < b₁ := by
        rcases hseen _ (List.mem_of_getElem? hL) with ⟨h1, -⟩ | h1
        · exact absurd (congrArg Prod.fst h1) hk
        · exact h1
      icases boundAuth_lb γb b₁ $$ Hba with ⟨Hba, #Hbl⟩
      imod Hcl $$ [Ho HL] with -
      · ileft
        iexists tags
        iframe Ho HL
      imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
      · iexists u
        iframe Hq
        iexists n, k₁, b₁, f, L
        iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
        ipureintro
        exact ⟨hpin, hfact, hseen⟩
      imodintro
      iright
      iexists b₁
      iframe Hbl
      ipureintro
      exact hlt
  · imod Hcl $$ [] with -
    · iright
      iexact HD
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
    · iexists u
      iframe Hq
      iexists n, k₁, b₁, f, L
      iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
      ipureintro
      exact ⟨hpin, hfact, hseen⟩
    imodintro
    ileft
    iapply (show (eraSpec (GF := GF) g).dead ⊢ genDead g from by rw [eraSpec_dead])
    iexact HD

/-- **The quarter for a discharge of `sends`**: with `w` bytes known sent, the invariant lends
its quarter of the mirror at a state with at least `w` bytes on the wire, to be given back
unchanged (for `toyLink_delete_sends` and `guar_sendsR`). -/
theorem uart_share_acc (w : Nat) :
    uartLinkInv (GF := GF) γ γp γs γl γb E j ∗ sentLb γs w ⊢
    |={⊤, ⊤ \ ↑(uartN .uart0)}=> ∃ u : UartState, ⌜w ≤ u.wire.length⌝ ∗
      devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗
      (devShareAt E (.uart .uart0) (1 : Qp).half.half u ={⊤ \ ↑(uartN .uart0), ⊤}=∗ True) := by
  iintro ⟨#Hinv, #Hlb⟩
  unfold uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n, %k, %b, %f, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown, Hba,
    Hl, %hseen⟩
  ihave %hle := sentAuth_lb_le γs u.wire.length w $$ [Hsa Hlb]
  · iframe Hsa Hlb
  imodintro
  iexists u
  iframe Hq
  isplitr
  · ipureintro
    exact hle
  iintro Hq
  iapply Hclose
  iexists u
  iframe Hq
  iexists n, k, b, f, L
  iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
  ipureintro
  exact ⟨hpin, hfact, hseen⟩

/-- A quarter of the mirror at a state with more than `jb` bytes on the wire, with the era's
certificate, guarantees the goal of `sends jb`. -/
theorem guar_sendsR (g : Nat) (jb : Nat) (u : UartState) :
    ⊢@{IProp GF} Lantana.guar
      iprop(devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗ genCertAt0 g E ∗
        ⌜jb < u.wire.length⌝)
      ((eraSpec (GF := GF) g).goal (Tag.sends jb)) := by
  show ⊢@{IProp GF} Lantana.guar _ ((toyReadings (GF := GF)).goal g (Tag.sends jb))
  rw [toyReadings_goal]
  refine Lantana.guar_state (fun σ _ => goalAt g (Tag.sends jb) σ) _ fun σ es tp => ?_
  by_cases hl : threadLive σ g
  · unfold genCertAt0
    iintro ⟨Hsi, Hu, ⟨-, -, #Hreg⟩, %hu⟩
    ihave Hera := stateInterp_eraInterp hl $$ [Hsi Hreg]
    · iframe Hsi Hreg
    unfold eraInterp
    icases Hera with ⟨-, -, -, Hdev⟩
    ihave %he := devInterp_uart0_share $$ [Hdev Hu]
    · iframe Hdev Hu
    ipureintro
    show jb < uartSent σ ∨ g < σ.gen
    unfold uartSent
    rw [show σ.m.devs.wire .uart0 = UartState.wire (σ.m.devs.st (.uart .uart0)) from rfl, he]
    exact .inl hu
  · rw [stateInterp_eq]
    unfold genCertAt0 powerInterp
    iintro ⟨⟨⟨Hgen, Hstart, -⟩, -⟩, -, ⟨#Hborn, #Hstarted, -⟩, -⟩
    ihave %hb := genAuth_born _ _ $$ Hgen Hborn
    ihave %hs := startAuth_started _ _ $$ Hstart Hstarted
    ipureintro
    refine .inr ?_
    rcases Nat.lt_or_ge g σ.gen with h | h
    · exact h
    · have hg : σ.gen = g := Nat.le_antisymm h hb
      have hp : σ.pow = false := by
        cases hp : σ.pow
        · rfl
        · exact absurd ⟨hp, hg⟩ hl
      simp [startCount, hp, hg] at hs

/-- **The primary's store of byte `n`, the invariant's side**: the accessor that the store's rule
with the dead case takes, in `devWriteAU`'s form with the alternative "the era is over".  It
opens the UART's invariant and the era's registry; the primary holds its half of the counter at
`n`, the durable fact if the byte is the third, and the record of its promise `sends n`, which
covers the byte about to be queued.  The link's quarter joins the invariant's (`toyLink_store`);
after the store both halves of the counter move to `n + 1`. -/
theorem uart_store_au (g : Nat) (n : Nat) (ks : OblId) (p : Lantana.Parent) (w : BitVec (8 * 1))
    (bt : BitVec 8) (hk : toyBytes[n]? = some bt) (hb : BitVec.extractLsb' 0 8 w = bt) :
    uartLinkInv (GF := GF) γ γp γs γl γb E j ∗
      Lantana.CrashRegistry.registry (eraSpec g) E.regNames ∗ genCertAt0 g E ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗ (⌜n + 1 < 3⌝ ∨ sectorDone) ∗
      Lantana.CrashRegistry.own E.regNames ks (Tag.sends n) p ⊢
    |={⊤,∅}=> (genDead g ∨ ∃ u : UartState, devFragAt E (.uart .uart0) u ∗
      ⌜((devSig (.uart .uart0)).write u 0 1 w).isSome⌝ ∗
      ▷ (∀ u' : UartState, ⌜(devSig (.uart .uart0)).write u 0 1 w = some u'⌝ -∗
        devFragAt E (.uart .uart0) u' ={∅,⊤}=∗
        MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat (n + 1)) ∗
        Lantana.CrashRegistry.own E.regNames ks (Tag.sends n) p)) := by
  have hN := eraGroupN_subset_diff_uartN g
  iintro ⟨#Hinv, #Hreg, #Hcert, Hc, Hd3, Hks⟩
  unfold uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n', %k, %b, %f, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown, Hba,
    Hl, %hseen⟩
  ihave %hn := cnt_agree γ n n' $$ [Hc Hcnt]
  · iframe Hc Hcnt
  subst hn
  imod Lantana.CrashRegistry.registry_acc ((eraSpec (GF := GF) g).regN_subset hN) $$ Hreg
    with ⟨H, Hcl⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · icases Lantana.CrashRegistry.get?_of_own $$ Ho Hks with ⟨%ht, Ho, Hks⟩
    ihave HL := (show (eraSpec (GF := GF) g).link tags ⊢ toyLink g tags from .rfl) $$ HL
    ihave #HregE := (show genCertAt0 g E ⊢ eraRegistered g E from by
      unfold genCertAt0; iintro ⟨-, -, #H⟩; iexact H) $$ Hcert
    have hks : ∃ k, get? tags k = some (Tag.sends (u.wire.length + u.tx.length)) :=
      ⟨ks, by rw [pinned_count hpin]; exact ht⟩
    icases toyLink_store (w := w) hks $$ [HregE Hq HL] with ⟨Hfrag, Hback⟩
    · iframe HregE Hq HL
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iright
    iexists u
    iframe Hfrag
    isplitr
    · ipureintro
      exact pinned_write_some hpin w
    inext
    iintro %u' %hw Hfrag
    imod Hmask
    icases Hback $$ %u' %hw Hfrag with ⟨Hq, HL⟩
    ihave HL := (show toyLink g tags ⊢ (eraSpec (GF := GF) g).link tags from .rfl) $$ HL
    imod Hcl $$ [Ho HL] with -
    · ileft
      iexists tags
      iframe Ho HL
    imod cnt_update γ n (n + 1) (Nat.le_succ n) $$ [Hc Hcnt] with ⟨Hc, Hcnt⟩
    · iframe Hc Hcnt
    obtain ⟨hwire, htx'⟩ := pinned_write_shape hpin hw
    have hp' := pinned_write hpin hk hb hw
    ihave Hsa := (show sentAuth (GF := GF) γs u.wire.length ⊢ sentAuth γs u'.wire.length from by
      rw [hwire]) $$ Hsa
    imod Hclose $$ [Hq Hcnt Hd3 Hcur' Hsa Hown Hba Hl] with -
    · iexists u'
      iframe Hq
      iexists n + 1, k, b, f, L
      iframe Hcnt Hd3 Hcur' Hlay Hsa Hown Hba Hl
      ipureintro
      refine ⟨hp', ⟨hwire ▸ hfact.1, fun _ => .inl htx'⟩, fun q hq => ?_⟩
      rcases hseen q hq with ⟨h1, -⟩ | h1
      · exact .inl ⟨h1, .inl htx'⟩
      · exact .inr h1
    imodintro
    iframe Hc Hks
  · -- the registry is dead: the era is over
    imod Hcl $$ [] with -
    · iright
      iexact HD
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown Hba Hl] with -
    · iexists u
      iframe Hq
      iexists n, k, b, f, L
      iframe Hcnt Hd Hcur' Hlay Hsa Hown Hba Hl
      ipureintro
      exact ⟨hpin, hfact, hseen⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro -
    ileft
    iapply (show (eraSpec (GF := GF) g).dead ⊢ genDead g from by rw [eraSpec_dead])
    iexact HD

/-- A new record of the root's current promise, in two halves. -/
theorem popsCur_alloc (k : OblId) (b : Nat) (f : Bool) :
    ⊢@{IProp GF} |==> ∃ γp, popsCur γp k b f ∗ popsCur γp k b f := by
  imod ghost_var_alloc (GF := GF) ((k, b, f) : OblId × Nat × Bool) with ⟨%γp, H⟩
  have h := (ghost_var_fractional (GF := GF) γp ((k, b, f) : OblId × Nat × Bool)).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  imodintro
  iexists γp
  unfold popsCur
  iapply h.1 $$ H

/-- **The boot's part for the first UART**, for the boot hook, at era `E`, generation `g` and the
root's thread `j`: from the era's half of the UART's mirror at reset and the root's records
that the power-on hands over (its children, none; half of the record of its bill, empty), in the
era's registry opened at `tags`.  It makes the root's first promise `pops 0` with the reserve
`ℵ + ℵ · ▽`, and the UART's invariant; it gives the link's quarter of the mirror at reset, the
primary's half of its counter at 0, the registry back with the promise, and the root's records,
which `root_start` takes. -/
theorem uart_boot (g : Nat) {tags : OblMap Tag} {Em : CoPset} :
    devFragAt E (.uart .uart0) Uart.reset ∗
      Lantana.CrashRegistry.opened (eraSpec (GF := GF) g) E.regNames tags ∗
      Lantana.CrashRegistry.kids E.regNames (.thread j) ∅ ∗ billIs j ∅ ⊢
    |={Em}=>m ∃ (γ₀ γp₀ γs₀ γl₀ γb₀ : GName) (k : OblId), ⌜get? tags k = none⌝ ∗
      uartLinkInv γ₀ γp₀ γs₀ γl₀ γb₀ E j ∗
      devShareAt E (.uart .uart0) (1 : Qp).half.half Uart.reset ∗
      MonoNat.auth_own γ₀ (.own (1 : Qp).half) (MaxNat.ofNat 0) ∗
      Lantana.CrashRegistry.opened (eraSpec g) E.regNames (insert tags k (Tag.pops 0)) ∗
      billIs j {k} ∗ rootRec E.regNames g j k 0 ∗ popsCur γp₀ k 0 false ∗ sentLb γs₀ 0 ∗
      Lantana.Obl.fuel k 0 (ℵ + ℵ * ▽) := by
  iintro ⟨Hfr, Ho, Hk, Hb⟩
  imod rootPromise_create (Em := Em) 0 (ℵ + ℵ * ▽) $$ Ho Hk Hb
    with ⟨%k, %hk, Ho, Hrec, Hown, #Hlay, Hfuel, Hb⟩
  imod MonoNat.own_alloc (GF := GF) (MaxNat.ofNat 0) with ⟨%γ₀, Hc, -⟩
  icases (cnt_halves γ₀ 0).1 $$ Hc with ⟨Hc1, Hc2⟩
  imod popsCur_alloc k 0 false with ⟨%γp₀, Hp1, Hp2⟩
  imod MonoNat.own_alloc (GF := GF) (MaxNat.ofNat 0) with ⟨%γs₀, Hsa, #Hsl⟩
  imod MonoNat.own_alloc (GF := GF) (MaxNat.ofNat 0) with ⟨%γb₀, Hba, -⟩
  imod MonoList.own_alloc (GF := GF) ([] : List (OblId × Nat)) with ⟨%γl₀, Hl, -⟩
  icases devShare_split $$ Hfr with ⟨Hq1, Hq2⟩
  imod inv_alloc (uartN .uart0) Em iprop(∃ u : UartState,
      devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗
      linkR γ₀ γp₀ γs₀ γl₀ γb₀ E.regNames j u) $$ [Hq1 Hc1 Hp1 Hsa Hown Hba Hl] with #Hinv
  · inext
    iexists Uart.reset
    iframe Hq1
    unfold linkR
    iexists 0, k, 0, false, []
    iframe Hc1 Hp1 Hlay Hown Hl
    isplitr
    · ipureintro
      exact pinned_reset
    isplitr
    · ileft
      ipureintro
      decide
    isplitr
    · ipureintro
      exact ⟨Nat.zero_le _, nofun⟩
    isplitl [Hsa]
    · rw [show Uart.reset.wire.length = 0 from rfl]
      unfold sentAuth
      iexact Hsa
    isplitl [Hba]
    · unfold boundAuth
      iexact Hba
    ipureintro
    exact fun p hp => nomatch hp
  imodintro
  iexists γ₀, γp₀, γs₀, γl₀, γb₀, k
  unfold uartLinkInv
  iframe Hinv Hq2 Hc2 Ho Hb Hrec Hp2 Hfuel
  isplitr
  · ipureintro
    exact hk
  unfold sentLb
  iexact Hsl

end waiter

end MachToy
