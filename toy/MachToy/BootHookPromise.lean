/-
MachToy: the boot hook of the client with promises (task B6).

At each power-on the power thread hands the boot hook the trace invariant, the boot resources of
the fresh era, the era's registry opened with no promise, and for each of the twelve forked
threads its record of its children, none, and half of the record of its bill, empty.  The hook
makes the era's first promises in a model update and gives the registry back at their tags with
the link; given the era's certificate it owes each thread its weakest precondition at its bill.

* The promises (`leaves_list` for the seven secondaries; `primary_promises_new`, `uart_boot`):
  `stores`, `sends 0` and `sends 1` under the primary, `leaves x` under each secondary,
  `pops 0` under the first UART's root.  Each creation answers that its key was free, so the
  earlier tags stay (`KeepsTags`).
* The link at the final tags (`link_boot`): the flag's part by the tag of `stores`, the
  secondaries' part by their tags, the UART's part by the quarter of its mirror at reset that
  `uart_boot` hands out, which covers nothing since the queue is empty.
* The threads: the harts at their threads' instances and bills (`primary_hartWPAt`,
  `secondary_hartWPAt`), the first UART's root from `root_start`, the second UART, the
  interrupt controller and the disk at the empty bill, as `toyBoot` sets them up.

Only the overlay has this file.
-/
import MachToy.PrimaryBoot
import MachToy.Boot
import MachToy.Theorem

noncomputable section

namespace MachToy

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std MachCSL
open LeanRV64D LeanRV64D.Functions
open Lantana
open scoped Lantana.Measure Lantana.TrSpec

section boot
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]

attribute [local instance] toyGroup

/-- KeepsTags is transitive. -/
theorem keepsTags_trans {P : Tag → Prop} {a b c : OblMap Tag} (h1 : KeepsTags P a b)
    (h2 : KeepsTags P b c) : KeepsTags P a c :=
  fun k t hP hk => h2 k t hP (h1 k t hP hk)

/-- **The secondaries' promises**: `leaves x` under the thread `f i` for the `i`-th hart `x` of
`l`, from their records, with the secondary's reserve each.  The tags keep the earlier ones and
gain a `leaves x` for each `x` of `l`. -/
theorem leaves_list (gen : Nat) (E : EraGS) {Em : CoPset} :
    ∀ (l : List CPU) (f : Nat → Nat) (tags : OblMap Tag),
      CrashRegistry.opened (eraSpec (GF := GF) gen) E.regNames tags ⊢
        ([∗list] i ↦ _x ∈ l, CrashRegistry.kids (GF := GF) E.regNames (.thread (f i)) ∅ ∗
          billIs (f i) ∅) -∗
        |={Em}=>m ∃ tags' : OblMap Tag,
          ⌜KeepsTags (fun _ => True) tags tags' ∧
            ∀ x ∈ l, ∃ k, get? tags' k = some (Tag.leaves x)⌝ ∗
          CrashRegistry.opened (eraSpec (GF := GF) gen) E.regNames tags' ∗
          [∗list] i ↦ x ∈ l, ∃ k : OblId, billIs (f i) {k} ∗
            @secPromise GF _ _ _ ⟨E, gen, f i⟩ k x secReserve
  | [], _, tags => by
    iintro Ho -
    imodintro
    iexists tags
    iframe Ho
    isplitr
    · ipureintro
      exact ⟨fun _ _ _ h => h, fun _ h => nomatch h⟩
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | x :: l, f, tags => by
    iintro Ho Hr
    icases BigSepL.bigSepL_cons.1 $$ Hr with ⟨⟨Hk, Hb⟩, Hr⟩
    imod leaves_new (Em := Em) gen E (f 0) x $$ Ho Hk Hb with ⟨%k, %hk, Ho, Hb, Hs⟩
    imod leaves_list gen E l (fun i => f (i + 1)) _ $$ Ho Hr with ⟨%tags', %⟨hkeep, hl⟩, Ho, Hl⟩
    imodintro
    iexists tags'
    iframe Ho
    isplitr
    · ipureintro
      refine ⟨keepsTags_trans (keepsTags_insert hk) hkeep, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨k, hkeep k _ trivial (get?_insert_eq rfl)⟩
      · exact hl y hy
    iapply BigSepL.bigSepL_cons.2
    iframe Hl
    iexists k
    iframe Hb Hs

/-- Every hart but the primary is a secondary of `cpus`. -/
theorem mem_cpus_tail : ∀ x : CPU, x ≠ primary → x ∈ cpus.tail := by decide

/-- **The link at the boot's tags**: at tags with a promise `stores` and a promise `leaves x` for
every secondary, the record of the era's names and the quarter of the first UART's mirror at
reset give the link. -/
theorem link_boot (gen : Nat) (E : EraGS) (tags : OblMap Tag)
    (hst : ∃ k, get? tags k = some Tag.stores)
    (hlv : ∀ x ∈ cpus.tail, ∃ k, get? tags k = some (Tag.leaves x)) :
    eraRegistered (GF := GF) gen E ∗ devShareAt E (.uart .uart0) (1 : Qp).half.half Uart.reset ⊢
      (eraSpec (GF := GF) gen).link tags := by
  iintro ⟨#Hreg, Hq⟩
  iapply (show toyLink (GF := GF) gen tags ⊢ (eraSpec (GF := GF) gen).link tags from .rfl)
  iapply toyLink_close
  iframe Hreg
  isplitr
  · unfold storesPart
    ileft
    ipureintro
    exact hst
  isplitr
  · unfold leavesPart
    iintro %x %hx
    ileft
    ipureintro
    exact hlv x (mem_cpus_tail x hx)
  unfold sendsPart sendsPartAt
  iexists Uart.reset
  iframe Hq
  ipureintro
  exact covered_empty rfl

end boot

section ambient
variable {GF : BundledGFunctors.{0}} [I : MachGS GF]

/-- The flag's cells as a power-on hands them, in the form of the flag's invariant's set-up
(`flag_of_cells` without `flag_alloc`). -/
theorem flagCells_of_bytes :
    ([∗list] a ∈ flagAddrs, a ↦ₕ bootHist a) ⊢@{IProp GF}
      [∗list] j ∈ List.range 8,
        (flagAddr + BitVec.ofNat 64 j) ↦ₕ [⟨0, 0, bootByte (flagAddr.toNat + j)⟩] := by
  unfold flagAddrs bytesAt
  rw [BigSepL.bigSepL_map]
  refine BigSepL.bigSepL_mono fun {_ j} hj => ?_
  have hj8 : j < 8 := List.mem_range.1 (List.mem_of_getElem? hj)
  have e : bootHist (flagAddr + BitVec.ofNat 64 j) =
      [⟨0, 0, bootByte (flagAddr.toNat + j)⟩] := by
    unfold bootHist
    rw [flag_image j hj8, flag_bootByte j hj8]
    rfl
  rw [e]

/-- A big separating conjunction over the harts: the primary's term, then the secondaries'. -/
theorem bigSepL_cpus_cons {Φ : Nat → CPU → IProp GF} :
    ([∗list] k ↦ c ∈ cpus, Φ k c) ⊣⊢ Φ 0 flagPrimary ∗ [∗list] k ↦ c ∈ cpus.tail, Φ (k + 1) c :=
  BigSepL.bigSepL_cons (xs := cpus.tail) (x := flagPrimary)

/-- A secondary's hart resources, at an era's instance. -/
def secHartRes [CurCtx] (cpu : CPU) (dq : DFrac) (v5 v6 v7 : BitVec 64) : IProp GF :=
  iprop(toyText ∗ mBoot cpu dq ∗ clockCells cpu ∗ ctxTok cpu curCtx ∗ pcIs cpu pcEntry ∗
    Register.x5 ↦ᵣ[cpu] v5 ∗ Register.x6 ↦ᵣ[cpu] v6 ∗ Register.x7 ↦ᵣ[cpu] v7)

end ambient

section hook
variable {GF : BundledGFunctors.{0}} [MachFixedGS GF]
  [GhostMapG GF OblId (Tag × Parent) OblMap] [MonoListG GF (OblId × Tag)]
  [GhostVarG GF (OblId × Nat × Bool)] [MonoListG GF (OblId × Nat)]

attribute [local instance] toyGroup

/-- **A secondary at its thread**, from its hart resources and the flag's invariant read at the
instance of any thread `j₀`: `secondary_hartWPAt` at its own thread `j`.  None of the resources
speaks of the thread, so they are the same at both instances. -/
theorem secondary_at [CurCtx] (E : EraGS) (gen : Nat) (j₀ j : ThreadId) (γf : GName) (k₁ : OblId)
    (p₁ : Parent) (k₂ : OblId) (x : CPU) (hx : x ≠ flagPrimary) (dq : DFrac)
    (v5 v6 v7 : BitVec 64) :
    @secPromise GF _ _ _ ⟨E, gen, j⟩ k₂ x secReserve ∗
      @flagPInv GF _ _ _ ⟨E, gen, j₀⟩ γf k₁ p₁ ∗
      secHartRes (I := toyEraAt (GF := GF) E gen j₀) x dq v5 v6 v7 ⊢
    hartWPAt gen E j (fun _ => 0) {k₂} x (pure ()) := by
  have hres : secHartRes (I := toyEraAt (GF := GF) E gen j₀) x dq v5 v6 v7 =
      secHartRes (I := toyEraAt (GF := GF) E gen j) x dq v5 v6 v7 := rfl
  have hinv : @flagPInv GF _ _ _ ⟨E, gen, j₀⟩ γf k₁ p₁ = @flagPInv GF _ _ _ ⟨E, gen, j⟩ γf k₁ p₁ :=
    rfl
  rw [hres, hinv]
  exact (by
    iintro ⟨Hsp, #Hf, Hres⟩
    unfold secHartRes
    icases Hres with ⟨#Ht, Hm, Hck, Htok, Hpc, H5, H6, H7⟩
    iapply @secondary_hartWPAt GF _ _ _ ⟨E, gen, j⟩ _ γf k₁ p₁ k₂ x hx dq v5 v6 v7
    iframe Ht Hf Hsp Hm Hck Htok Hpc H5 H6 H7)

/-- **The primary at its thread** `j`: `primary_hartWPAt` at the instance `⟨E, gen, j⟩`, with its
promises' records as the boot makes them, at the era's names, generation and thread. -/
theorem primary_boot [CurCtx] (E : EraGS) (gen : Nat) (j jr : ThreadId) (γ γp γs γl γb γf : GName)
    (γd : DiskNames) (k₁ ka kb : OblId) (K : OblIds) (dq : DFrac)
    (v5 v6 v7 v28 v29 v30 v31 : BitVec 64) :
    letI : MachGS GF := toyEraAt E gen j
    toyText ∗ @flagPInv GF _ _ _ ⟨E, gen, j⟩ γf k₁ (.thread j) ∗ flagPrim γf ∗
      uartLinkInv γ γp γs γl γb E jr ∗ MonoNat.auth_own γ (.own (1 : Qp).half) (MaxNat.ofNat 0) ∗
      diskReqInv γd ∗ stageTok γd 0 ∗
      (⌜k₁ ∉ bill01 ka kb ∧ ka ≠ kb ∧ ka ∈ K ∧ kb ∈ K⌝ ∗
        CrashRegistry.kids (GF := GF) E.regNames (.obl k₁) ∅ ∗
        (∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
          (eraSpec (GF := GF) gen) k₁ Tag.stores P Q) ∗
        Obl.fuel k₁ 0 stReserve ∗
        (CrashRegistry.own (GF := GF) (Tag := MachGroupGS.Tag (GF := GF)) E.regNames ka
            (Tag.sends 0) (.thread j) ∗ CrashRegistry.kids (GF := GF) E.regNames (.obl ka) ∅ ∗
          (∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
            (eraSpec (GF := GF) gen) ka (Tag.sends 0) P Q)) ∗
        (CrashRegistry.own (GF := GF) (Tag := MachGroupGS.Tag (GF := GF)) E.regNames kb
            (Tag.sends 1) (.thread j) ∗ CrashRegistry.kids (GF := GF) E.regNames (.obl kb) ∅ ∗
          (∃ P Q : IProp GF, CrashRegistry.promisePers (Tag := MachGroupGS.Tag (GF := GF))
            (eraSpec (GF := GF) gen) kb (Tag.sends 1) P Q)) ∗
        CrashRegistry.kids (GF := GF) E.regNames (.thread j) K ∗
        [∗set] f ∈ bill01 ka kb, Obl.fuel f 1 sReserve) ∗
      mBoot flagPrimary dq ∗ clockCells flagPrimary ∗ ctxTok flagPrimary curCtx ∗
      pcIs flagPrimary pcEntry ∗
      Register.x5 ↦ᵣ[flagPrimary] v5 ∗ Register.x6 ↦ᵣ[flagPrimary] v6 ∗
      Register.x7 ↦ᵣ[flagPrimary] v7 ∗ Register.x28 ↦ᵣ[flagPrimary] v28 ∗
      Register.x29 ↦ᵣ[flagPrimary] v29 ∗ Register.x30 ↦ᵣ[flagPrimary] v30 ∗
      Register.x31 ↦ᵣ[flagPrimary] v31 ⊢
      hartWPAt gen E j (fun _ => 0) ((bill01 ka kb).insert k₁) flagPrimary (pure ()) :=
  @primary_hartWPAt GF _ _ _ _ _ ⟨E, gen, j⟩ _ γ γp γs γl γb jr γf γd k₁ ka kb K dq
    v5 v6 v7 v28 v29 v30 v31

/-- **The toy's boot hook with promises**, for the toy's trace predicate (`heq`) and the crash
predicate of the client that writes one sector (`hc`). -/
theorem toyBootHookP (heq : MachFixedGS.obsPred (GF := GF) = toyObsPred)
    (hc : MachFixedGS.crashPred (GF := GF) =
      writeCrash (MachFixedGS.diskName (GF := GF)) (MachFixedGS.swapName (GF := GF))) :
    BootHook (GF := GF) (fun _ => True) writeMirror (fun _ _ => iprop(emp))
      (fun _ => iprop(emp)) := by
  intro n E gen σ hbf hdv _
  obtain ⟨ds0, hds⟩ := hdv
  letI : MachGS GF := toyEraAt E gen n
  have hrows : powerBootRes0 writeMirror (fun _ _ => iprop(emp)) (fun _ => iprop(emp)) E gen σ
      ⊢@{IProp GF}
      genCertAt0 gen E ∗ ([∗list] cpu ∈ cpus, regCellsNoPins (regName (GF := GF) cpu) (σ.regs cpu)) ∗
      memCells (MachGS.era (GF := GF)) σ.mem ∗ ([∗list] cpu ∈ cpus, ∃ ξ : CtxId, ctxTok cpu ξ) ∗
      kmapStatic ∗ wireInv ∗ ([∗list] d ∈ DevId.all, devFrag (GF := GF) d (σ.devs.st d)) ∗
      crashInv :=
    pull_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  iintro ⟨#Ho, Hres, Hop, Hrecs⟩
  icases hrows $$ Hres with ⟨#H0, Hr, Hm, Htok, #Hk, #Hw, Hf, #Hci⟩
  rw [hds]
  icases devFrags_reset ds0 $$ Hf with ⟨Hu0, Hu1, Hpl, Hv⟩
  -- the forked threads' records
  iunfold forkedRecs at Hrecs
  ihave Hrecs := (bigSepL_range_length _ (powerFork gen)).1 $$ Hrecs
  unfold powerFork
  icases BigSepL.bigSepL_append.1 $$ Hrecs with ⟨Hrh, Hrd⟩
  rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map, List.length_map, show cpus.length = 8 from rfl]
  have hcons : ([∗list] k ↦ _x ∈ cpus, iprop(CrashRegistry.kids (GF := GF) E.regNames
      (.thread (n + k)) ∅ ∗ billIs (n + k) ∅)) ⊢
      iprop((CrashRegistry.kids (GF := GF) E.regNames (.thread (n + 0)) ∅ ∗ billIs (n + 0) ∅) ∗
        [∗list] k ↦ _x ∈ cpus.tail, iprop(CrashRegistry.kids (GF := GF) E.regNames
          (.thread (n + (k + 1))) ∅ ∗ billIs (n + (k + 1)) ∅)) :=
    (BigSepL.bigSepL_cons (xs := cpus.tail) (x := flagPrimary)).1
  ihave Hrh := hcons $$ Hrh
  icases Hrh with ⟨⟨Hk0, Hb0⟩, Hrs⟩
  rw [show DevId.all = [.uart .uart0, .uart .uart1, .plic, .virtio] from rfl]
  icases BigSepL.bigSepL_cons.1 $$ Hrd with ⟨⟨Hk8, Hb8⟩, Hrd⟩
  icases BigSepL.bigSepL_cons.1 $$ Hrd with ⟨⟨-, Hb9⟩, Hrd⟩
  icases BigSepL.bigSepL_cons.1 $$ Hrd with ⟨⟨-, Hb10⟩, Hrd⟩
  icases BigSepL.bigSepL_cons.1 $$ Hrd with ⟨⟨-, Hb11⟩, -⟩
  rw [show n + (0 + 8) = n + 8 + 0 by omega, show n + (0 + 1 + 8) = n + 8 + 1 by omega,
    show n + (0 + 1 + 1 + 8) = n + 8 + 2 by omega, show n + (0 + 1 + 1 + 1 + 8) = n + 8 + 3 by omega]
  -- the era's first promises: the primary's three, the secondaries', the first UART's root's
  imod primary_promises_new (Em := ⊤ \ ↑erasN) gen E (n + 0) $$ Hop Hk0 Hb0
    with ⟨%k₁, %ka, %kb, Ho1, Hb0, Hown1, #W1, %⟨hk1, hab⟩, Hk1k, #Hk1p, Hk1f, Hka, Hkak,
      #Hkap, Hkb, Hkbk, #Hkbp, HK0, HS⟩
  imod leaves_list (Em := ⊤ \ ↑erasN) gen E cpus.tail (fun i => n + (i + 1)) _ $$ Ho1 Hrs
    with ⟨%tags2, %⟨hkeep2, hlv⟩, Ho2, Hsecs⟩
  imod uart_boot E (n + 8 + 0) gen (Em := ⊤ \ ↑erasN) $$ [Hu0 Ho2 Hk8 Hb8]
    with ⟨%γ, %γp, %γs, %γl, %γb, %kp, %hkp, #Hinv, Hq, Hc0, Ho3, Hb8, Hrr, Hcur, #Hsl, Hpf⟩
  · iframe Hu0 Ho2 Hk8 Hb8
  have hka1 : ka ≠ k₁ := fun h => hk1 (by rw [← h]; simp [bill01])
  have hkb1 : kb ≠ k₁ := fun h => hk1 (by rw [← h]; simp [bill01])
  have hst : ∃ k, get? (insert tags2 kp (Tag.pops 0)) k = some Tag.stores :=
    ⟨k₁, keepsTags_insert (P := fun _ => True) hkp k₁ _ trivial (hkeep2 k₁ _ trivial (by
      rw [get?_insert_ne hkb1, get?_insert_ne hka1, get?_insert_eq rfl]))⟩
  have hlv' : ∀ x ∈ cpus.tail, ∃ k, get? (insert tags2 kp (Tag.pops 0)) k = some (Tag.leaves x) :=
    fun x hx => let ⟨k, hk⟩ := hlv x hx; ⟨k, keepsTags_insert (P := fun _ => True) hkp k _ trivial hk⟩
  ihave #HregE : eraRegistered gen E $$ []
  · unfold genCertAt0
    icases H0 with ⟨-, -, #H⟩
    iexact H
  imodintro
  iexists insert tags2 kp (Tag.pops 0)
  iframe Ho3
  isplitl [Hq]
  · iapply link_boot gen E _ hst hlv'
    iframe HregE Hq
  -- with the era's certificate: the set-ups and the twelve threads
  iintro #Hcert
  ihave #Hreg := (show genCertAt (GF := GF) gen E ⊢
      CrashRegistry.registry (eraSpec (GF := GF) gen) E.regNames from by
    unfold genCertAt
    iintro ⟨-, #H⟩
    iexact H) $$ Hcert
  icases image_carve σ hbf $$ Hm with ⟨Ht, Hrq, Hfl, Hz⟩
  imod text_of_cells $$ [Ht] with #Ht
  · iframe Hk Ht
  imod (@flagP_alloc GF _ _ _ ⟨E, gen, n + 0⟩ ⊤ k₁ (.thread (n + 0))) $$ [Hfl Hown1]
    with ⟨%γf, #HfInv, Hprim⟩
  · iframe Hown1 W1
    iapply flagCells_of_bytes $$ Hfl
  imod disk_boot hc ds0 $$ [Hv Hrq Hz] with ⟨%γd, #Hd, Hst, Hdv⟩
  · iframe Hci Hv Hrq Hz
  imod uartInv_alloc .uart1 Uart.reset ⊤ $$ Hu1 with #Hi1
  imod plicInv_alloc Plic.reset ⊤ $$ Hpl with #Hip
  imod harts_carve σ hbf $$ Hr with Hr
  imodintro
  iunfold forkedWPs
  rw [show cpus.length = 8 from rfl]
  isplitr [Hdv Hrr Hcur Hpf Hb8 Hb9 Hb10 Hb11]
  · -- the harts: the primary at the thread `n`, the secondaries after it
    iapply (bigSepL_cpus_cons (Φ := fun k cpu => iprop(∃ B : OblIds, billIs (n + k) B ∗
      hartWPAt gen E (n + k) (fun _ => 0) B cpu (pure ())))).2
    icases (bigSepL_cpus_cons).1 $$ Hr with ⟨Hr0, Hr⟩
    icases (bigSepL_cpus_cons).1 $$ Htok with ⟨⟨%ξ, Ht0⟩, Htok⟩
    isplitl [Hr0 Ht0 Hprim Hst Hc0 Hb0 Hk1k Hk1f Hka Hkak Hkb Hkbk HK0 HS]
    · iexists _
      iframe Hb0
      iunfold hartCells at Hr0
      icases Hr0 with ⟨Hm0, Hck0, Hpc0, H5, H6, H7, H28, H29, H30, H31⟩
      iapply @primary_boot GF _ _ _ _ _ ⟨ξ, .bare⟩ E gen (n + 0) (n + 8 + 0) γ γp γs γl γb γf γd
        k₁ ka kb ((bill01 ka kb).insert k₁) (DFrac.own 1) _ _ _ _ _ _ _
      iframe Ht HfInv Hprim Hinv Hc0 Hd Hst Hm0 Hck0 Ht0 Hpc0 H5 H6 H7 H28 H29 H30 H31
      iframe Hk1k Hk1p Hk1f Hka Hkak Hkap Hkb Hkbk Hkbp HK0 HS
      ipureintro
      exact ⟨hk1, hab, by simp [bill01], by simp [bill01]⟩
    · ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [Hr Htok]
      · iframe Hr Htok
      ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [H Hsecs]
      · iframe H Hsecs
      iapply BigSepL.bigSepL_impl $$ H
      imodintro
      iintro %k %c %hc' ⟨⟨Hrc, %ξ, Htc⟩, %k₂, Hb2, Hsp⟩
      iexists {k₂}
      iframe Hb2
      iunfold hartCells at Hrc
      icases Hrc with ⟨Hm1, Hck1, Hpc1, H5, H6, H7, -, -, -, -⟩
      iapply @secondary_at GF _ _ _ _ _ ⟨ξ, .bare⟩ E gen (n + 0) (n + (k + 1)) γf k₁ (.thread (n + 0)) k₂
        c (cpus_tail_ne c (List.mem_of_getElem? hc')) (DFrac.own 1) _ _ _
      iframe Hsp HfInv
      unfold secHartRes
      iframe Ht Hm1 Hck1 Htc Hpc1 H5 H6 H7
  · -- the device roots
    rw [show DevId.all = [.uart .uart0, .uart .uart1, .plic, .virtio] from rfl]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hrr Hcur Hpf Hb8]
    · iexists {kp}
      iframe Hb8
      iapply (show rootCtx (GF := GF) γ γp γs γl γb E gen (n + 8 + 0) ∗
          rootRec E.regNames gen (n + 8 + 0) kp 0 ∗ popsCur γp kp 0 false ∗ sentLb γs 0 ∗
          Obl.fuel kp 0 (ℵ + ℵ * ▽) ⊢
          devWPAt gen E (n + 8 + 0) (fun _ => 0) {kp} (.uart .uart0) rootTask (pure ()) from
        root_start γ γp γs γl γb E gen (n + 8 + 0) heq (fun _ => 0) kp)
      iframe Hrr Hcur Hsl Hpf
      unfold rootCtx
      iframe Hinv Hreg H0 Ho
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hb9]
    · iexists ∅
      iframe Hb9
      iapply (show wpDev (GF := GF) (.uart .uart1) rootTask (DevM.pure ()) ⊢
          devWPAt gen E _ (fun _ => 0) ∅ (.uart .uart1) rootTask (pure ()) from
        devWPAt_of_wpDev (toyEraAt (GF := GF) E gen n) _ _ _ _ _)
      iapply uart1_safe_toy heq
      iframe Hi1 Ho
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hb10]
    · iexists ∅
      iframe Hb10
      iapply (show wpDev (GF := GF) .plic rootTask (DevM.pure ()) ⊢
          devWPAt gen E _ (fun _ => 0) ∅ .plic rootTask (pure ()) from
        devWPAt_of_wpDev (toyEraAt (GF := GF) E gen n) _ _ _ _ _)
      iapply plic_safe
      iframe Hip Hw
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hb11 Hdv]
    · iexists ∅
      iframe Hb11
      iapply (show wpDev (GF := GF) .virtio rootTask (DevM.pure ()) ⊢
          devWPAt gen E _ (fun _ => 0) ∅ .virtio rootTask (pure ()) from
        devWPAt_of_wpDev (toyEraAt (GF := GF) E gen n) _ _ _ _ _)
      iexact Hdv
    iapply BigSepL.bigSepL_nil.2
    iempintro

end hook

end MachToy
