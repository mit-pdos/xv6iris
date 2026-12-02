/-
MachCSL: a hart's operations on its era's group, in model updates in front of a step (lane
`mach-toy`, task M2d).

A hart that keeps a promise opens its era's crash registry, discharges the promise, or reads a
fact of its era's interpretation.  Each of these is a model update in front of the hart's next
step: the update has custody of the state interpretation, so a registry that answers that the
era is over ends the proof by the rule for a dead hart (`wpHartAt_dead`).  None of them is
inside a step's accessor.

* `wpHartIn_bill_cert`: the update is handed the era's certificate and the hart's half of the
  record of its bill, and may change the bill.
* `wpHartIn_registry`: the registry opened at its tags, with the link, and closed at the tags
  the update leaves; the dead answer is taken here.
* `wpHartIn_discharge`: a promise of the hart's discharged with a resource that guarantees the
  goal's reading and keeps the link, the bill cleaned.
* `wpHartIn_eraFact`: a pure fact of the era's interpretation, read beside a persistent resource
  while the era is live; otherwise the era is over.

All are uniform in the counts and at any bill.  Nothing of the base changes: they are proved
from `wpHartAt`'s definition, `mupd_lwp`, `mupd_of_stateInterp`, the registry's operations and
`bill_erase_discharged`.
-/
import MachCSL.WpAt
import MachCSL.Bills

noncomputable section

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

section group
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF] [MachGroupGS GF]

/-- **A promise made under a forked thread**, at a power-on, by the boot hook: a promise with tag
`t` whose left side reads `True` (`hleft`), made under thread `j`, whose records the power-on
hands over (`forkedRecs`: its children, none, and half of the record of its bill, empty), in the
era's registry opened at the tags `tags`.  The obligation `k`, not registered before, joins the
thread's bill with a reserve `μ` of its fuel at the tag's layer; the thread gets the records of
the promise.  The formula of the goal is "generation `g` is over", which guarantees every goal
(`guar_genDead_eraSpec`); the thread discharges with a resource of its own. -/
theorem promise_new_under {γr : CrashRegistry.Names} {g : Nat}
    {tags : OblMap (MachGroupGS.Tag (GF := GF))} {j : ThreadId} {E : CoPset}
    (t : MachGroupGS.Tag (GF := GF)) (μ : Measure)
    (hleft : ⊢@{IProp GF} iprop(True) ⊨ₜ (eraSpec (GF := GF) g).left t) :
    CrashRegistry.opened (eraSpec g) γr tags ⊢@{IProp GF}
      CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      |={E}=>m ∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.opened (eraSpec g) γr (insert tags k t) ∗ billIs j {k} ∗
        CrashRegistry.own γr k t (.thread j) ∗ CrashRegistry.kids γr (.thread j) {k} ∗
        CrashRegistry.kids γr (.obl k) ∅ ∗
        (∃ P Q : IProp GF, CrashRegistry.promisePers (eraSpec g) k t P Q) ∗
        Wit.layer k ((eraSpec (GF := GF) g).layer t) ∗
        Obl.fuel k ((eraSpec (GF := GF) g).layer t) μ := by
  iintro Ho Hk Hb
  icases CrashRegistry.promise_create_true (E := E) t (genDead g) hleft $$ Ho Hk with ⟨Kp, Hcr⟩
  imod bill_obl_new (E := E) ((eraSpec (GF := GF) g).layer t) μ $$ Hb Kp
    with ⟨%k, -, Hb, Kp, Kk, Oa, #W, Hf⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · inext
    iapply guar_genDead_eraSpec
  imodintro
  iexists k
  rw [show (∅ : OblIds).insert k = {k} from rfl]
  iframe Ho Hb Hk Hown Hkk W Hf
  isplitr
  · ipureintro
    exact hk
  iexists iprop(True), genDead g
  iexact U

end group

section fixed
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]

/-- While era `g` is live, the state interpretation holds the interpretation of the era that
`eraRegistered g E` names.  (`MachToy.stateInterp_eraInterp` is the same lemma in the toy.) -/
theorem stateInterp_eraInterp_at {g : Nat} {E : EraGS} {σ : GState} {es : List Obs}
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

/-- Beside the state interpretation, the first part of era `g`'s certificate shows that the era
is live or over. -/
theorem stateInterp_live_or_over {g : Nat} {E : EraGS} {σ : GState} {es : List Obs}
    {tp : Lantana.ThreadPool Expr} (hl : ¬ threadLive σ g) :
    Lantana.stateInterp σ es tp ∗ genCertAt0 g E ⊢@{IProp GF} ⌜g < σ.gen⌝ := by
  rw [stateInterp_eq]
  unfold genCertAt0 powerInterp
  iintro ⟨⟨⟨Hg, Hst, -⟩, -⟩, #Hborn, #Hstart, -⟩
  ihave %h1 := genAuth_born _ _ $$ Hg Hborn
  ihave %h2 := startAuth_started _ _ $$ Hst Hstart
  ipureintro
  unfold threadLive at hl
  unfold startCount at h2
  cases hp : σ.pow <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at h2 <;>
    simp only [hp, true_and, Bool.false_eq_true, false_and, not_false_eq_true] at hl <;> omega

/-- Past generation `g`, the state interpretation shows that `g` is over. -/
theorem stateInterp_genDead {g : Nat} {σ : GState} {es : List Obs}
    {tp : Lantana.ThreadPool Expr} (h : g < σ.gen) :
    Lantana.stateInterp σ es tp ⊢@{IProp GF} genDead g := by
  rw [stateInterp_eq]
  unfold powerInterp
  iintro ⟨⟨Hg, -⟩, -⟩
  iapply genAuth_get_dead _ _ h $$ Hg

end fixed

variable {GF : BundledGFunctors.{0}} [MachGS GF]

/-- **A model update in front of a hart's step**, at every counts: it is handed the era's
certificate and the hart's half of the record of its bill, and gives back a bill. -/
theorem wpHartIn_bill_cert {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit} :
    (genCert -∗ billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpHartIn i B' cpu m) ⊢@{IProp GF}
      wpHartIn i B cpu m := by
  iintro H
  iunfold wpHartIn
  iintro %c
  iunfold wpHartAt
  iintro #Hcert Hc #Hr Hb
  iapply mupd_lwp
  ispecialize H $$ Hcert Hb
  iapply mupd_wand $$ [Hc] H
  iintro ⟨%B', Hb, Hwp⟩
  iunfold wpHartIn at Hwp
  ispecialize Hwp $$ %c
  iunfold wpHartAt at Hwp
  iapply Hwp $$ Hcert Hc Hr Hb

/-- The era's certificate, in front of a hart's step. -/
theorem wpHartIn_cert {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit} :
    (genCert -∗ wpHartIn i B cpu m) ⊢@{IProp GF} wpHartIn i B cpu m := by
  iintro H
  iapply wpHartIn_bill_cert
  iintro #Hcert Hb
  imodintro
  iexists B
  iframe Hb
  iapply H $$ Hcert

/-- **The era's registry opened in front of a hart's step.**  The update is handed the registry
opened at its tags, the link at them and the hart's half of the record of its bill, and gives
back the registry at new tags with the link there, and a bill.  If the registry answers that the
era is over, the hart is dead, and its weakest precondition holds at any bill. -/
theorem wpHartIn_registry {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit} :
    (∀ tags, CrashRegistry.opened (eraSpec (genId (GF := GF))) (MachGS.regNames (GF := GF)) tags -∗
      (eraSpec (genId (GF := GF))).link tags -∗ billIs i B -∗
      |={⊤ \ ↑(eraSpec (GF := GF) (genId (GF := GF))).regN}=>m ∃ tags' B',
        CrashRegistry.opened (eraSpec (genId (GF := GF))) (MachGS.regNames (GF := GF)) tags' ∗
        (eraSpec (genId (GF := GF))).link tags' ∗ billIs i B' ∗ wpHartIn i B' cpu m) ⊢@{IProp GF}
      wpHartIn i B cpu m := by
  have hN : (↑(eraSpec (GF := GF) (genId (GF := GF))).N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro H
  iapply wpHartIn_bill_cert
  iintro #Hcert Hb
  ihave #Hr := genCert_registry $$ Hcert
  imod CrashRegistry.registry_acc ((eraSpec (genId (GF := GF))).regN_subset hN) $$ Hr
    with ⟨Hc, Hclose⟩
  rw [eraSpec_dead]
  icases Hc with (⟨%tags, Ho, HL⟩ | #HD)
  · imod H $$ %tags Ho HL Hb with ⟨%tags', %B', Ho, HL, Hb, Hwp⟩
    imod Hclose $$ [Ho HL] with -
    · ileft
      iexists tags'
      iframe Ho HL
    imodintro
    iexists B'
    iframe Hb Hwp
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iexists B
    iframe Hb
    iunfold wpHartIn
    iintro %c
    iapply wpHartAt_dead cpu m $$ HD

/-- **A promise discharged in front of a hart's step**: the promise `k` with tag `t`, recorded
under the node `p` with the children `K`, with no children of its own, is discharged with a
resource `R` that guarantees its goal's reading (`hR`) and keeps the link when the promise goes
(`hlink`).  The registry hands `R` back, the node's children lose `k`, and the hart's bill is
cleaned of it. -/
theorem wpHartIn_discharge {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit} {k : OblId}
    {t : MachGroupGS.Tag (GF := GF)} {p : Parent} {K : OblIds} (R : IProp GF)
    (hR : ⊢ R ⊨ₜ (eraSpec (GF := GF) (genId (GF := GF))).goal t)
    (hlink : ∀ tags : OblMap (MachGroupGS.Tag (GF := GF)), get? tags k = some t →
      R ∗ (eraSpec (genId (GF := GF))).link tags ⊢@{IProp GF}
        R ∗ (eraSpec (genId (GF := GF))).link (delete tags k)) :
    CrashRegistry.own (MachGS.regNames (GF := GF)) k t p ∗
      CrashRegistry.kids (MachGS.regNames (GF := GF)) (.obl k) ∅ ∗
      CrashRegistry.kids (MachGS.regNames (GF := GF)) p K ∗
      (∃ P Q, CrashRegistry.promisePers (eraSpec (genId (GF := GF))) k t P Q) ∗ R ∗
      (CrashRegistry.kids (MachGS.regNames (GF := GF)) p (K.erase k) -∗ R -∗ Obl.discharged k -∗
        wpHartIn i (B.erase k) cpu m)
    ⊢@{IProp GF} wpHartIn i B cpu m := by
  have hN : (↑(eraSpec (GF := GF) (genId (GF := GF))).N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro ⟨Hown, Hkk, Hk, ⟨%P, %Q, #U⟩, HR, Hwp⟩
  iapply wpHartIn_registry
  iintro %tags Ho HL Hb
  icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
  imod CrashRegistry.promise_discharge_drop
      ((eraSpec (genId (GF := GF))).oblN_ndot_subset_diff hN k) $$ Ho Hown Hkk Hk U [] HR
    with ⟨Ho, Hk, HR, #Hd⟩
  · inext
    iapply hR
  icases hlink tags ht $$ [HR HL] with ⟨HR, HL⟩
  · iframe HR HL
  imod bill_erase_discharged $$ Hb Hd with Hb
  imodintro
  iexists delete tags k, B.erase k
  iframe Ho HL Hb
  iapply Hwp $$ Hk HR Hd

/-- **A fact of the era's interpretation, read in front of a hart's step**: if, beside the
persistent resource `Q`, the era's interpretation at any machine shows `P`, then the hart may
assume `P`.  While the era is live the state interpretation holds its interpretation; otherwise
the era is over and the hart is dead. -/
theorem wpHartIn_eraFact {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit}
    (Q : IProp GF) [Persistent Q] (P : Prop)
    (hQ : ∀ σ : MState, eraInterp (MachGS.era (GF := GF)) σ ∗ Q ⊢@{IProp GF} ⌜P⌝) :
    Q ∗ (⌜P⌝ -∗ wpHartIn i B cpu m) ⊢@{IProp GF} wpHartIn i B cpu m := by
  iintro ⟨#HQ, Hwp⟩
  iapply wpHartIn_bill_cert
  iintro #Hcert Hb
  icases genCert_parts $$ Hcert with ⟨#Hborn, #Hstart, #Hreg⟩
  ihave #H0 : genCertAt0 (genId (GF := GF)) (MachGS.era (GF := GF)) $$ []
  · unfold genCertAt0
    iframe Hborn Hstart Hreg
  imod (mupd_of_stateInterp (E₁ := ⊤) (E₂ := ⊤) (P := iprop(⌜P⌝ ∨ genDead (genId (GF := GF)))))
    $$ [] with Hf
  · iintro %n %σ %es %tp Hs
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hback
    imodintro
    imod Hback
    imodintro
    by_cases hl : threadLive σ (genId (GF := GF))
    · have hfact : Lantana.stateInterp σ es tp ∗ eraRegistered (genId (GF := GF))
          (MachGS.era (GF := GF)) ∗ Q ⊢@{IProp GF} ⌜P⌝ := by
        iintro ⟨Hs, #Hreg, #HQ⟩
        ihave Hera := stateInterp_eraInterp_at hl $$ [Hs Hreg]
        · iframe Hs Hreg
        iapply hQ σ.m $$ [Hera HQ]
        iframe Hera HQ
      icases (persistent_entails_left hfact) $$ [Hs Hreg HQ] with ⟨⟨Hs, -, -⟩, %h⟩
      · iframe Hs Hreg HQ
      iframe Hs
      ileft
      ipureintro
      exact h
    · icases (persistent_entails_left (stateInterp_live_or_over hl)) $$ [Hs H0]
        with ⟨⟨Hs, -⟩, %hlt⟩
      · iframe Hs H0
      icases (persistent_entails_left (stateInterp_genDead hlt)) $$ Hs with ⟨Hs, #Hd⟩
      iframe Hs
      iright
      iexact Hd
  icases Hf with (%h | #Hd)
  · imodintro
    iexists B
    iframe Hb
    iapply Hwp $$ %h
  · imodintro
    iexists B
    iframe Hb
    iunfold wpHartIn
    iintro %c
    iapply wpHartAt_dead cpu m $$ Hd

end MachCSL
