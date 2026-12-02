/-
MachToy: the primary's store of a byte to the first UART, keeping the link, through the accessor
that may answer that the era is over (lane `mach-toy`, task M3h, the check of item 3).

The link (`toyLink`, `MachToy/Group.lean`) holds a quarter of the first UART's mirror.  A store of
the next byte must join that quarter with the UART invariant's into the half the step needs, and
split it back at the new state (`toyLink_store`).  The link sits in the era's registry, so the
store's accessor opens the registry inside the step, and there the registry may answer that the
era is over.  `uart0_writeAUd` builds the accessor `devWriteAUd` (`MachCSL/WpMmodeDevDead.lean`)
for that store: it opens the UART's invariant and then the registry, answers dead if the registry
does, and otherwise takes the link's quarter with the primary's record of its promise
`sends j`.

The first UART's invariant with a quarter of the mirror is another task's.  Its side is a
premise here, `uartSide N j w Ψ`: opened at `⊤`, it hands out its quarter at a state whose next
byte is `j`, and takes back its quarter at the state the store leaves.  `primary_sbA_dead` shows
the accessor in the primary's first byte store at a bill (`wpIn_m_sb_dev_dead`).
-/
import MachToy.ToyHart
import MachToy.RulesCheck
import MachCSL.WpMmodeDevDead

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)] [ToyHart]

/-- **The first UART's invariant's side of a store of the byte `w`**, as the premise of the check:
opened at `⊤`, at the namespace `N`, it hands out its quarter of the mirror at a state `u` whose
next byte is the `j`-th, and, given its quarter back at the state the store leaves, closes and
gives `Ψ`. -/
def uartSide (N : Namespace) (j : Nat) (w : BitVec (8 * 1)) (Ψ : IProp GF) : IProp GF := iprop%
  |={⊤, ⊤ \ ↑N}=> ∃ u : UartState,
    devShareAt (MachGS.era (GF := GF)) (.uart .uart0) (1 : Qp).half.half u ∗
    ⌜u.wire.length + u.tx.length = j⌝ ∗
    (∀ u' : UartState, ⌜Uart.writeN u 0 1 w = some u'⌝ -∗
      devShareAt (MachGS.era (GF := GF)) (.uart .uart0) (1 : Qp).half.half u' ={⊤ \ ↑N, ⊤}=∗ Ψ)

/-- **The accessor of the primary's store of its `j`-th byte, with the link**: from the era's
certificate, the primary's record of its promise `sends j` and the UART invariant's side, the
accessor that may answer dead.  It opens the invariant and then the registry, at a namespace `N`
apart from the era's group (`hN`).  If the registry answers dead, so does the accessor.
Otherwise the record shows `sends j` registered, and `toyLink_store` joins the two quarters into
the half the step needs and keeps the link at the state the store leaves.  The record comes
back. -/
theorem uart0_writeAUd (N : Namespace)
    (hN : (↑(eraSpec (GF := GF) (genId (GF := GF))).N : CoPset) ⊆ ⊤ \ ↑N)
    (k : OblId) (j : Nat) (p : Parent) (w : BitVec (8 * 1)) (Ψ : IProp GF) :
    genCert (GF := GF) ∗ promRec k (Tag.sends j) p ∗ uartSide N j w Ψ ⊢
      devWriteAUd (.uart .uart0) 0 1 w iprop(Ψ ∗ promRec k (Tag.sends j) p) := by
  iintro ⟨#Hcert, Hown, HU⟩
  unfold devWriteAUd uartSide
  imod HU with ⟨%u, Hq, %hj, Hback⟩
  ihave #Hr := genCert_registry $$ Hcert
  icases genCert_parts $$ Hcert with ⟨-, -, #Hreg⟩
  imod CrashRegistry.registry_acc ((eraSpec (genId (GF := GF))).regN_subset hN) $$ Hr
    with ⟨Hc, Hclose⟩
  rw [eraSpec_dead]
  icases Hc with (⟨%tags, Ho, HL⟩ | #HD)
  · -- live: the record shows `sends j` registered, and the link's quarter joins the invariant's
    icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%hk, Ho, Hown⟩
    rw [eraSpec_link_toy]
    icases toyLink_store (u := u) (w := w) ⟨k, by rw [hj]; exact hk⟩ $$ [Hreg Hq HL]
      with ⟨Hfrag, Hcont⟩
    · iframe Hreg Hq HL
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hmask
    iright
    iexists u
    iframe Hfrag
    isplit
    · ipureintro
      exact uart_writeN_thr_isSome u w
    inext
    iintro %u' %hwr Hfrag
    icases Hcont $$ %u' %hwr Hfrag with ⟨Hq, HL⟩
    imod Hmask
    imod Hclose $$ [Ho HL] with -
    · ileft
      iexists tags
      iframe Ho
      rw [eraSpec_link_toy]
      iexact HL
    imod Hback $$ %u' %hwr Hq with HΨ
    imodintro
    iframe HΨ Hown
  · -- dead: the accessor answers so, and the rule refutes it
    iapply fupd_mask_intro LawfulSet.empty_subset
    iintro -
    ileft
    iexact HD

/-- **The primary's first byte store at a bill, keeping the link**: `sb t2, 0(t3)` at `pcSbA`,
`wpIn_m_sb_dev_dead` with the accessor `uart0_writeAUd`.  It costs `hartLarge` of each
obligation of the primary's bill `B`. -/
theorem primary_sbA_dead [CurCtx] (B : OblIds) (cpu : CPU) (dq : DFrac) (z : BootGarb)
    (v : BitVec 64) (N : Namespace)
    (hN : (↑(eraSpec (GF := GF) (genId (GF := GF))).N : CoPset) ⊆ ⊤ \ ↑N)
    (k : OblId) (j : Nat) (p : Parent) (Ψ : IProp GF) :
    toyText (GF := GF) ∗ genCert ∗ Obl.fuels B hartLarge ∗ mConf cpu dq (bootConfOf z) ∗
    clockCells cpu ∗ pcIs cpu pcSbA ∗ ctxTok cpu curCtx ∗ gpr cpu 28#5 (DFrac.own 1) uartAddr ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗ promRec k (Tag.sends j) p ∗
    uartSide N j (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (mConf cpu dq (bootConfOf z) -∗ clockCells cpu -∗ pcIs cpu pcLiB -∗ ctxTok cpu curCtx -∗
        gpr cpu 28#5 (DFrac.own 1) uartAddr -∗ gpr cpu 7#5 (DFrac.own 1) v -∗ Ψ -∗
        promRec k (Tag.sends j) p -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu := by
  have e := wpIn_m_sb_dev_dead (GF := GF) B cpu dq (bootConfOf z) (bootConfOf_ok z) pcSbA 0#12
    28#5 7#5 (by decide) (by decide) uartAddr v (.uart .uart0) 0 uartAddr (by decide)
    uartAddr_decode uartAddr_byteOk (bootConfOf_pmpOkAt z uartAddr 1)
    iprop(Ψ ∗ promRec k (Tag.sends j) p)
  rw [show pcSbA + instrLen false = pcLiB by decide] at e
  iintro ⟨#Ht, #Hcert, Hf, HmConf, Hclock, Hpc, Htok, Hrs1, Hrs2, Hown, HU, HΦ⟩
  iapply e
  iframe Hf HmConf Hclock Hpc Htok Hrs1 Hrs2
  isplitl []
  · iapply (text_instr (GF := GF) pcSbA _ (by rfl)) $$ Ht
  isplitl [Hown HU]
  · iapply uart0_writeAUd N hN k j p _ Ψ
    iframe Hcert Hown HU
  inext
  iintro HmConf Hclock Hpc Htok Hrs1 Hrs2 ⟨HΨ, Hown⟩
  iapply HΦ $$ HmConf Hclock Hpc Htok Hrs1 Hrs2 HΨ Hown

end toy

end MachToy
