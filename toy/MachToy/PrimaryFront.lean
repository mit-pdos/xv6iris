/-
MachToy: the primary's operations on the first UART's promises in front of a step (task M2e).

The primary owes `sends j` for each byte `j` it stores to the first UART: more than `j` bytes are
sent, or the era is over.  This file gives it, as rules on the hart's weakest precondition at a
bill, the model updates it makes in front of a step: a new promise `sends j` under its thread
(`sends_new`), the discharge of `sends j` once byte `j` is known sent (`sends_discharge`), the
waiter's look at the UART's invariant (`peek_front`, M3a's `uart_peek`), and the passage when the
root's promise it waited on is found discharged (`seen_front`, M3a's `uart_seen_discharged`).  It
also gives the UART invariant's side of a byte store in the form of task M3h's check
(`primary_uartSide`).

Each rule opens the era's registry through `wpHartIn_bill_cert` or `wpHartIn_registry`
(`MachCSL/WpAtPromise.lean`); a dead registry ends the proof as a dead hart.

Only the overlay has this file.
-/
import MachToy.UartRoot
import MachToy.UartStoreDead
import MachToy.SecondaryPromise

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

section toy
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)] [ToyHart]

variable (γ γp γs γl γb : GName) (jr : ThreadId)

/-- **The UART invariant's side of the primary's store of byte `n`**, in the form of task M3h's
check (`uartSide`): with the primary's half of the counter at `n` and, for the third byte, the
durable fact, the invariant lends its quarter of the mirror at a state holding `n` bytes, sent or
queued, and takes it back at the state the store leaves, with both halves of the counter at
`n + 1`. -/
theorem primary_uartSide (n : Nat) (w : BitVec (8 * 1)) (bt : BitVec 8)
    (hk : toyBytes[n]? = some bt) (hb : BitVec.extractLsb' 0 8 w = bt) :
    uartLinkInv (GF := GF) γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗ (⌜n + 1 < 3⌝ ∨ sectorDone) ⊢
    uartSide (uartN .uart0) n w (MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat (n + 1))) := by
  iintro ⟨#Hinv, Hc, Hd3⟩
  unfold uartSide uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n', %k, %b, %f, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown, Hba,
    Hl, %hseen⟩
  ihave %hn := cnt_agree γ n n' $$ [Hc Hcnt]
  · iframe Hc Hcnt
  subst hn
  imodintro
  iexists u
  iframe Hq
  isplitr
  · ipureintro
    exact pinned_count hpin
  iintro %u' %hw Hq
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
  iexact Hc

/-- **A new promise `sends j` under the primary's thread**, in front of a step: it joins the
bill, with the primary's records of it, its layer, 1, and a reserve `μ` of its fuel.  A new
`sends` keeps the link (`toyLink_insert_sends`). -/
theorem sends_new (j : Nat) (μ : Measure) (K : OblIds) {B : OblIds} {cpu : CPU} {m : SailM Unit} :
    promKids (GF := GF) (.thread (threadId (GF := GF))) K ∗
      (∀ k : OblId, ⌜k ∉ K⌝ -∗ promRec k (Tag.sends j) (.thread (threadId (GF := GF))) -∗ promKids (.thread (threadId (GF := GF))) (K.insert k) -∗
        promKids (.obl k) ∅ -∗ promPers k (Tag.sends j) -∗ Wit.layer k 1 -∗ Obl.fuel k 1 μ -∗
        wpHartIn (threadId (GF := GF)) (B.insert k) cpu m) ⊢
    wpHartIn (threadId (GF := GF)) B cpu m := by
  have hleft : ⊢@{IProp GF} iprop(True) ⊨ₜ (eraSpec (GF := GF) (genId (GF := GF))).left
      (Tag.sends j) := by
    rw [show (eraSpec (GF := GF) (genId (GF := GF))).left (Tag.sends j) = TrSpec.true from rfl]
    exact guar_true
  iintro ⟨Hk, Hwp⟩
  iapply wpHartIn_registry
  iintro %tags Ho HL Hb
  have hc := CrashRegistry.promise_create_true (S := eraSpec (GF := GF) (genId (GF := GF)))
    (γ := MachGS.regNames (GF := GF)) (tags := tags)
    (E := ⊤ \ ↑(eraSpec (GF := GF) (genId (GF := GF))).regN) (p := .thread (threadId (GF := GF)))
    (K := K) (Tag.sends j) (genDead (genId (GF := GF))) hleft
  rw [show (eraSpec (GF := GF) (genId (GF := GF))).layer (Tag.sends j) = (1 : Layer) from rfl] at hc
  icases hc $$ Ho Hk with ⟨Kp, Hcr⟩
  imod bill_obl_new (E := ⊤ \ ↑(eraSpec (GF := GF) (genId (GF := GF))).regN) (1 : Layer) μ
    $$ Hb Kp with ⟨%k, %hkK, Hb, Kp, Kk, Oa, #W, Hf⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · inext
    iapply guar_genDead_eraSpec
  imodintro
  iexists insert tags k (Tag.sends j), B.insert k
  iframe Ho Hb
  isplitl [HL]
  · rw [eraSpec_link_toy, eraSpec_link_toy]
    iapply toyLink_insert_sends j hk $$ HL
  iapply Hwp $$ %k %hkK Hown Hk Hkk [] W Hf
  iexists iprop(True), genDead (genId (GF := GF))
  iexact U

/-- **The primary discharges `sends j`** in front of a step, once more than `j` bytes are known
sent: the UART's invariant lends its quarter of the mirror, which with the era's certificate
guarantees the goal (`guar_sendsR`) and lets the promise leave the link
(`toyLink_delete_sends`).  The bill is cleaned of the promise. -/
theorem sends_discharge (kj : OblId) (j : Nat) (K : OblIds) (w : Nat) (hjw : j < w)
    {i : ThreadId} {B : OblIds} {cpu : CPU} {m : SailM Unit} :
    uartLinkInv (GF := GF) γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗ sentLb γs w ∗
      promRec kj (Tag.sends j) (.thread (threadId (GF := GF))) ∗ promKids (.obl kj) ∅ ∗
      promKids (.thread (threadId (GF := GF))) K ∗ promPers kj (Tag.sends j) ∗
      (promKids (.thread (threadId (GF := GF))) (K.erase kj) -∗ wpHartIn i (B.erase kj) cpu m) ⊢
    wpHartIn i B cpu m := by
  have hN := eraGroupN_subset_diff_uartN (genId (GF := GF))
  iintro ⟨#Hinv, #Hlb, Hown, Hkk, Hk, ⟨%P, %Q, #U⟩, Hwp⟩
  iapply wpHartIn_bill_cert
  iintro #Hcert Hb
  icases genCert_parts $$ Hcert with ⟨#Hborn, #Hstart, #Hreg⟩
  ihave #H0 : genCertAt0 (genId (GF := GF)) (MachGS.era (GF := GF)) $$ []
  · unfold genCertAt0
    iframe Hborn Hstart Hreg
  ihave #Hr := genCert_registry $$ Hcert
  unfold uartLinkInv
  imod (inv_acc_timeless (E := ⊤) (N := uartN .uart0) (fun _ h => CoPset.subseteq_top _ h)) $$ Hinv
    with ⟨⟨%u, Hq, HR⟩, Hclose⟩
  unfold linkR
  icases HR with ⟨%n, %k, %b, %f, %L, Hcnt, %hpin, Hd, Hcur', %hfact, #Hlay, Hsa, Hown', Hba,
    Hl, %hseen⟩
  ihave %hle := sentAuth_lb_le γs u.wire.length w $$ [Hsa Hlb]
  · iframe Hsa Hlb
  imod CrashRegistry.registry_acc ((eraSpec (GF := GF) (genId (GF := GF))).regN_subset hN) $$ Hr
    with ⟨Hc, Hcl⟩
  rw [eraSpec_dead]
  icases Hc with (⟨%tags, Ho, HL⟩ | #HD)
  · icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
    imod CrashRegistry.promise_discharge_drop
        ((eraSpec (GF := GF) (genId (GF := GF))).oblN_ndot_subset_diff hN kj)
        (R := iprop(devShareAt (MachGS.era (GF := GF)) (.uart .uart0) (1 : Qp).half.half u ∗
          genCertAt0 (genId (GF := GF)) (MachGS.era (GF := GF)) ∗ ⌜j < u.wire.length⌝))
        $$ Ho Hown Hkk Hk U [] [Hq] with ⟨Ho, Hk, HR, #Hdis⟩
    · inext
      iapply guar_sendsR (GF := GF) (MachGS.era (GF := GF)) (genId (GF := GF)) j u
    · iframe Hq H0
      ipureintro
      omega
    icases HR with ⟨Hq, -, -⟩
    rw [eraSpec_link_toy]
    icases toyLink_delete_sends ht (Nat.lt_of_lt_of_le hjw hle) $$ [Hreg Hq HL] with ⟨Hq, HL⟩
    · iframe Hreg Hq HL
    imod Hcl $$ [Ho HL] with -
    · ileft
      iexists _
      iframe Ho
      rw [eraSpec_link_toy]
      iexact HL
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown' Hba Hl] with -
    · iexists u
      iframe Hq
      iexists n, k, b, f, L
      iframe Hcnt Hd Hcur' Hlay Hsa Hown' Hba Hl
      ipureintro
      exact ⟨hpin, hfact, hseen⟩
    imod bill_erase_discharged $$ Hb Hdis with Hb
    imodintro
    iexists B.erase kj
    iframe Hb
    iapply Hwp $$ Hk
  · imod Hcl $$ [] with -
    · iright
      iexact HD
    imod Hclose $$ [Hq Hcnt Hd Hcur' Hsa Hown' Hba Hl] with -
    · iexists u
      iframe Hq
      iexists n, k, b, f, L
      iframe Hcnt Hd Hcur' Hlay Hsa Hown' Hba Hl
      ipureintro
      exact ⟨hpin, hfact, hseen⟩
    imodintro
    iexists B
    iframe Hb
    iunfold wpHartIn
    iintro %c
    iapply wpHartAt_dead cpu m $$ HD

/-- **The waiter's look in front of a step**: M3a's `uart_peek` as a rule.  With byte `jb`
stored, either more than `jb` bytes are sent, or the hart sees the root's current promise with
its bound between `x` and `jb`, and its layer. -/
theorem peek_front (n jb x : Nat) (hj : jb < n) {i : ThreadId} {B : OblIds} {cpu : CPU}
    {m : SailM Unit} :
    uartLinkInv (GF := GF) γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗
      MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) ∗ boundLb γb x ∗
      (MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat n) -∗
        ((∃ w, ⌜jb < w⌝ ∗ sentLb γs w) ∨
          ∃ (ii : Nat) (k : OblId) (b : Nat), ⌜x ≤ b ∧ b ≤ jb⌝ ∗ Wit.layer k 0 ∗
            popsSeen γl ii k b) -∗
        wpHartIn i B cpu m) ⊢
    wpHartIn i B cpu m := by
  iintro ⟨#Hinv, Hc, #Hx, Hwp⟩
  iapply wpHartIn_bill_cert
  iintro #- Hb
  imod uart_peek γ γp γs γl γb (MachGS.era (GF := GF)) jr n jb x hj $$ [Hc] with ⟨Hc, Hr⟩
  · iframe Hinv Hc Hx
  imodintro
  iexists B
  iframe Hb
  iapply Hwp $$ Hc Hr

/-- **The passage when the root's promise is found discharged**, in front of a step: M3a's
`uart_seen_discharged` as a rule.  The current bound has passed the seen promise's; if the era is
over, the hart is dead. -/
theorem seen_front (ii : Nat) (k : OblId) (b : Nat) {i : ThreadId} {B : OblIds} {cpu : CPU}
    {m : SailM Unit} :
    uartLinkInv (GF := GF) γ γp γs γl γb (MachGS.era (GF := GF)) jr ∗ popsSeen γl ii k b ∗
      Obl.discharged k ∗ ((∃ b', ⌜b < b'⌝ ∗ boundLb γb b') -∗ wpHartIn i B cpu m) ⊢
    wpHartIn i B cpu m := by
  iintro ⟨#Hinv, #Hs, #Hd, Hwp⟩
  iapply wpHartIn_bill_cert
  iintro #Hcert Hb
  ihave #Hr := genCert_registry $$ Hcert
  imod uart_seen_discharged γ γp γs γl γb (MachGS.era (GF := GF)) jr (genId (GF := GF)) ii k b
    $$ [] with (#HD | Hr')
  · iframe Hinv Hr Hs Hd
  · imodintro
    iexists B
    iframe Hb
    iunfold wpHartIn
    iintro %c
    iapply wpHartAt_dead cpu m $$ HD
  · imodintro
    iexists B
    iframe Hb
    iapply Hwp $$ Hr'

end toy

end MachToy
