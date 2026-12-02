/-
MachToy: the toy's items 2 to 6 from the readings, on traces (task S2).

This is the half of the toy's theorem that needs no program logic.  The toy's global formula
guarantees a trace specification `toyG`: always, the eras' reading at the toy's readings
(`erasReading toyReadings`, `MachCSL/Resources.lean`), and always, the reading of the client's
trace predicate (`traceReading`).  Its external reading gives items 2 to 6 of the toy's theorem
on every behaviour (`toyG_external_subset`).  That is the premise `G.external ⊆ R` of MachCSL's
adequacy (`PowerAdequacy`, the overlay's `MachCSL/Adequacy.lean`), with `R` the items on a behaviour
(`ToyItems`).  Adequacy's conclusion, `R` with "no thread is ever stuck", then gives the toy's
six items on every run that satisfies the bundle of hypotheses (`toySpec_of_items`).

Items 3 to 5 follow as in Lantana's ToyMach (`Lantana/ToyMach/Liveness.lean`), in three steps.
Within era `g`, at one position, the link's reading registers a promise whose goal is the item's
goal or "generation `g` is over" (Lantana's `CrashRegistry.eventually_of_spec`).  Across the
eras, the eras' reading gives at every position the escape "the power is off" or the reading of
the current era's group (`always_erasReading_groups`), and Lantana's
`CrashRegistry.leadsTo_of_groups` assembles the eras one at a time.  On a behaviour a generation
ends only by a cut, which turns "generation `g` is over" into "the power is off"
(`Fairness.Era.leadsTo_or_powerOff_of_forall_gen`, `MachCSL/Liveness/Hyps.lean`).  The three
steps are chained once, for every client of MachCSL's eras, in `eraForm_of_erasReading`.  Each
item then names the tag that the link registers for its trigger, and reads the tag's goal.

Items 2 and 6 read the client's trace predicate.  Its reading is a predicate of the state and
the events so far: the events are well formed and, if the third byte is among them, the sector
is written.  The client registers the predicate as an "always" formula with that reading; this
file takes the reading as given.
-/
import MachToy.Readings

noncomputable section

namespace MachToy

open MachCSL
open Iris.Std (get?)
open Lantana (OblMap Trace TrProp TrSpec isBehavior)
open Lantana.CrashRegistry (eventually_of_spec leadsTo_of_groups)
open scoped Lantana.TrProp Lantana.TrSpec

variable {GF : Iris.BundledGFunctors.{0}}

/-! ## The eras' reading, at every position -/

/-- Always, the eras' reading gives at every position the escape "the power is off", or the
reading of the group of the current era `g`, with the generation `g`.  The form is the premise
of Lantana's `CrashRegistry.leadsTo_of_groups`.  It holds for every client's readings `Rd`, and
belongs beside `erasReading` in `MachCSL/Resources.lean`. -/
theorem always_erasReading_groups {Tg : Type} (Rd : EraReadings Tg GF) :
    (□ₛ erasReading Rd).external ⊆
      □ₜ ((TrProp.state fun σ _ => σ.pow = false) ∨ₜ
        ∃ₜ g, (TrProp.state fun σ _ => σ.gen = g) ∧ₜ (Rd.era g).spec.external) := by
  refine TrProp.always_mono ?_
  rintro τ (hp | ⟨g, ⟨hg, -⟩, hs⟩)
  · exact .inl hp
  · exact .inr ⟨g, hg, TrProp.always_elim τ hs⟩

/-! ## The era form from the eras' reading -/

/-- **The era form from the eras' reading.**  On a behaviour on which the eras' reading holds
always, whenever `T` holds, later `Q` holds or the power is off, provided that, for every
generation `g` and some predicate `R g` on the tags:

* where `T` holds and era `g` is live, the reading of era `g`'s link at the tags `tags`
  registers a promise whose tag satisfies `R g` (`hlink`);
* the goal of every such tag gives `Q` or "generation `g` is over" (`hgoal`).

Where the power is off, `T` meets the era form at once.  Where it is on, at generation `g`, the
link registers a promise, whose until gives its goal (`CrashRegistry.eventually_of_spec`), or the
group of era `g` is dead, which is "generation `g` is over".  The eras are assembled by
`CrashRegistry.leadsTo_of_groups`, and the end of a generation becomes the power off on a
behaviour.  The lemma only chains those three; it holds for every client of MachCSL's eras and
belongs in `MachCSL/Liveness/`, beside `Fairness.Era.leadsTo_or_powerOff_of_forall_gen`. -/
theorem eraForm_of_erasReading {Tg : Type} (Rd : EraReadings Tg GF) {T Q : TrProp Pos}
    (R : Nat → Tg → Prop)
    (hlink : ∀ g tags, ((Rd.linkSpec g tags).external ∧ₜ T ∧ₜ
        TrProp.state fun σ _ => threadLive σ g) ⊆ ⌜∃ k t, get? tags k = some t ∧ R g t⌝ₜ)
    (hgoal : ∀ g t, R g t →
        (Rd.goal g t).external ⊆ (Q ∨ₜ TrProp.state fun σ _ => g < σ.gen))
    {τ : Run} (hbeh : isBehavior τ) (h : (□ₛ erasReading Rd).external τ) :
    Fairness.Spec.eraForm T Q τ := by
  -- the trigger where the power is on
  have hon : Fairness.Spec.eraForm (T ∧ₜ TrProp.state fun σ _ => σ.pow = true) Q τ := by
    refine Fairness.Era.leadsTo_or_powerOff_of_forall_gen hbeh (fun _ hT => hT.2) fun g => ?_
    refine leadsTo_of_groups (fun g' => Rd.era g')
      (D := TrProp.state fun σ _ => σ.pow = false) (fun g' => TrProp.state fun σ _ => σ.gen = g')
      ?_ ?_ τ (always_erasReading_groups Rd τ h)
    · rintro τ' ⟨hD, ⟨-, hp⟩, -⟩
      have hD : τ'.now.cfg.2.pow = false := hD
      have hp : τ'.now.cfg.2.pow = true := hp
      rw [hp] at hD
      cases hD
    · rintro g' τ' ⟨hs, hc, ⟨hT, hp⟩, hg⟩
      have hg : τ'.now.cfg.2.gen = g := hg
      obtain rfl : g' = g := (show τ'.now.cfg.2.gen = g' from hc).symm.trans hg
      refine eventually_of_spec (R g')
        (T := (T ∧ₜ TrProp.state fun σ _ => σ.pow = true) ∧ₜ
          TrProp.state fun σ _ => σ.gen = g') ?_ (fun t hR => hgoal g' t hR) ?_ τ'
        ⟨hs, ⟨hT, hp⟩, hg⟩
      · rintro tags τ'' ⟨hl, ⟨hT', hp'⟩, hg'⟩
        exact hlink g' tags τ'' ⟨hl, hT', hp', hg'⟩
      · rintro τ'' ⟨hd, -⟩
        exact TrProp.eventually_intro τ'' (.inr hd)
  -- the trigger where the power is off meets the era form at once
  refine TrProp.leadsTo_iff.mpr fun n hn hT => ?_
  by_cases hp : (τ.seq n).cfg.2.pow = true
  · exact TrProp.leadsTo_iff.mp hon n hn ⟨hT, hp⟩
  · exact ⟨n, Nat.le_refl _, .inr (Bool.of_not_eq_true hp)⟩

/-! ## Items 3 to 5 -/

/-- **Item 3 on traces.**  On a behaviour on which the eras' reading at the toy's readings holds
always, the primary stores the flag: where era `g` is live and the flag is not stored, the link
registers a promise `stores`, whose goal is that the flag is stored or generation `g` is over. -/
theorem primaryStores_of_erasReading {τ : Run} (hbeh : isBehavior τ)
    (h : (□ₛ erasReading (toyReadings (GF := GF))).external τ) : primaryStores τ :=
  eraForm_of_erasReading toyReadings (fun _ t => t = Tag.stores)
    (fun _ _ _ ⟨hl, hT, hlive⟩ => (hl.1 hlive hT.2).imp fun _ hk => ⟨_, hk, rfl⟩)
    (fun _ _ ht _ hg => by subst ht; exact hg) hbeh h

/-- **Item 4 on traces.**  On a behaviour on which the eras' reading at the toy's readings holds
always, every secondary `x` leaves the spin: where era `g` is live and `x` has not seen the
stored flag, the link registers a promise `leaves x`, whose goal is that `x` is past the spin or
generation `g` is over. -/
theorem leavesSpin_of_erasReading {τ : Run} (hbeh : isBehavior τ)
    (h : (□ₛ erasReading (toyReadings (GF := GF))).external τ) : leavesSpin τ := fun x hx =>
  eraForm_of_erasReading toyReadings (fun _ t => t = Tag.leaves x)
    (fun _ _ _ ⟨hl, hT, hlive⟩ => (hl.2.1 hlive x hx hT.2).imp fun _ hk => ⟨_, hk, rfl⟩)
    (fun _ _ ht _ hg => by subst ht; exact hg) hbeh h

/-- **Item 5 on traces.**  On a behaviour on which the eras' reading at the toy's readings holds
always, the first UART sends what it queues: where era `g` is live, the first UART's queue is
not empty and it has sent `n` bytes, the link registers a promise `sends b` for some `b` at or
past `n`, whose goal is that more than `b` bytes are sent or generation `g` is over. -/
theorem bytesLive_of_erasReading {τ : Run} (hbeh : isBehavior τ)
    (h : (□ₛ erasReading (toyReadings (GF := GF))).external τ) : bytesLive τ := fun n =>
  eraForm_of_erasReading toyReadings (fun _ t => ∃ b, t = Tag.sends b ∧ n ≤ b)
    (fun _ _ τ' ⟨hl, hT, hlive⟩ => by
      obtain ⟨k, b, hk, hb⟩ := hl.2.2 hlive hT.1
      have hn : uartSent τ'.now.cfg.2 = n := hT.2
      exact ⟨k, _, hk, b, rfl, hn ▸ hb⟩)
    (fun _ _ ⟨b, ht, hb⟩ _ hg => by
      subst ht
      exact hg.imp_left fun h => Nat.lt_of_le_of_lt hb h)
    hbeh h

/-! ## Items 2 and 6 -/

/-- **The reading of the client's trace predicate**: at a position, the events so far are well
formed and, if the first UART has sent the third byte in some era so far, the disk's sector
holds the kernel's data. -/
def traceReading : TrSpec Expr GState Obs GF :=
  TrSpec.stateEvents fun σ es _ => EventsWellFormed es ∧ (thirdSent es → sectorWritten σ)

/-- **Item 2 on traces.**  Always, the trace predicate's reading gives that the events so far
are well formed. -/
theorem eventsWellFormed_of_traceReading :
    (□ₛ traceReading (GF := GF)).external ⊆ eventsWellFormed :=
  TrProp.always_mono fun _ h => h.1

/-- **Item 6 on traces.**  Always, the trace predicate's reading gives that, once the first
UART has sent the third byte, the disk's sector holds the kernel's data. -/
theorem writeDurable_of_traceReading :
    (□ₛ traceReading (GF := GF)).external ⊆ writeDurable :=
  TrProp.always_mono fun _ h => h.2

/-! ## The premise of adequacy -/

/-- **The toy's trace specification**: always, the eras' reading at the toy's readings, and
always, the reading of the client's trace predicate.  The toy's global formula is the eras'
always formula (`erasAlways`) with the trace predicate's, and guarantees it. -/
def toyG : TrSpec Expr GState Obs GF :=
  (□ₛ erasReading (toyReadings (GF := GF))) ∧ₛ □ₛ traceReading

/-- Items 2 to 6 of the toy's theorem, on a behaviour: the trace property adequacy concludes from
`toyG`. -/
def ToyItems : TrProp Pos := fun τ =>
  isBehavior τ →
    eventsWellFormed τ ∧ primaryStores τ ∧ leavesSpin τ ∧ bytesLive τ ∧ writeDurable τ

/-- **The premise of adequacy.**  The external reading of `toyG` gives items 2 to 6 on every
behaviour.  This is the premise `G.external ⊆ R` of MachCSL's adequacy (`PowerAdequacy`) at
`G = toyG` and `R = ToyItems`. -/
theorem toyG_external_subset : (toyG (GF := GF)).external ⊆ ToyItems := by
  rintro τ ⟨he, ht⟩ hbeh
  exact ⟨eventsWellFormed_of_traceReading τ ht, primaryStores_of_erasReading hbeh he,
    leavesSpin_of_erasReading hbeh he, bytesLive_of_erasReading hbeh he,
    writeDurable_of_traceReading τ ht⟩

/-- **The toy's six items from adequacy's conclusion.**  On a run that satisfies the bundle of
hypotheses, `ToyItems` with "no thread is ever stuck", the conclusion of `PowerAdequacy` at
`R = ToyItems`, gives the toy's six items. -/
theorem toySpec_of_items {τ : Run} (hh : Fairness.Hyps τ) (h : ToyItems τ) (hn : noStuck τ) :
    ToySpec τ :=
  let ⟨h₂, h₃, h₄, h₅, h₆⟩ := h hh.run
  ⟨hn, h₂, h₃, h₄, h₅, h₆⟩

/-- The toy's theorem from adequacy's conclusion on every run that satisfies the bundle. -/
theorem toyTheorem_of_items (h : ∀ τ : Run, Fairness.Hyps τ → ToyItems τ ∧ noStuck τ) :
    ToyTheorem :=
  fun τ hh => toySpec_of_items hh (h τ hh).1 (h τ hh).2

end MachToy
