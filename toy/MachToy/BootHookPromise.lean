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

end MachToy
