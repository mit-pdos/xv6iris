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
def rootR (g : Nat) (E : EraGS) (b : Nat) : IProp GF :=
  iprop(∃ u : UartState, devShareAt E (.uart .uart0) (1 : Qp).half.half u ∗ genCertAt0 g E ∗
    ⌜b < u.wire.length ∨ u.tx = []⌝)

/-- **The discharging resource guarantees the goal of `pops b`.**  While era `g` is live, the
quarter agrees with the era's devices; otherwise the certificate says that the generation is
past `g`. -/
theorem guar_rootR (g : Nat) (E : EraGS) (b : Nat) :
    ⊢@{IProp GF} Lantana.guar (rootR g E b) ((eraSpec (GF := GF) g).goal (Tag.pops b)) := by
  show ⊢@{IProp GF} Lantana.guar (rootR g E b) ((toyReadings (GF := GF)).goal g (Tag.pops b))
  rw [toyReadings_goal]
  refine Lantana.guar_state (fun σ _ => goalAt g (Tag.pops b) σ) _ fun σ es tp => ?_
  by_cases hl : threadLive σ g
  · unfold rootR genCertAt0
    iintro ⟨Hsi, %u, Hu, ⟨-, -, #Hreg⟩, %hu⟩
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
    iintro ⟨⟨⟨Hgen, Hstart, -⟩, -⟩, %u, -, ⟨#Hborn, #Hstarted, -⟩, -⟩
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
registry `γr`: its thread's children, the promise's record and children, its persistent part,
with the left formula `True` and the goal formula "generation `g` is over". -/
def rootRec (γr : Lantana.CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId) (b : Nat) :
    IProp GF :=
  iprop(Lantana.CrashRegistry.kids γr (.thread j) {k} ∗
    Lantana.CrashRegistry.own γr k (Tag.pops b) (.thread j) ∗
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
        rootRec γr g j k b ∗ Lantana.Wit.layer k 0 ∗ Lantana.Obl.fuel k 0 μ ∗ billIs j {k} := by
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
    Lantana.CrashRegistry.opened (eraSpec (GF := GF) g) γr tags ⊢ rootRec γr g j k b -∗ R -∗
      |={Em}=>m Lantana.CrashRegistry.opened (eraSpec g) γr (delete tags k) ∗
        Lantana.CrashRegistry.kids γr (.thread j) ∅ ∗ R ∗ Lantana.Obl.discharged k := by
  unfold rootRec
  iintro Ho ⟨Hk, Hown, Hkk, #U⟩ HR
  imod Lantana.CrashRegistry.promise_discharge_drop hN (R := R) $$ Ho Hown Hkk Hk U [] HR
    with ⟨Ho, Hk, HR, #Hd⟩
  · inext
    iapply hR
  imodintro
  rw [show ({k} : OblIds).erase k = ∅ from Lantana.OblIds.erase_singleton k]
  iframe Ho Hk HR Hd

end toy

end MachToy
