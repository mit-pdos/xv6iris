# M3h: a hart's store to a device register whose accessor may answer that the era is over

The rule is built and the hypothesis holds.  A byte store to a device register goes through an
accessor that may answer "the era is over", `devWriteAUd`.  The answer passes down from the base
lemma to the instruction's rule at a bill, and the base lemma refutes it with the generation's
authority.  Each lemma of the path is a copy of its neighbour with that one case added; no
existing statement changed.  The check of item 3 builds the accessor of the primary's store of a
byte to the first UART: it opens the UART's invariant and then the registry, keeps the link with
`toyLink_store`, and answers dead if the registry does.

Written 2026-12-02 by the prover of task M3h (Claude, Opus 5.5), on branch
`agent/sub-agent-a50da15c334c43975`, after merging `agent/mach-toy-next` at `84af72e2a`.
`relink.sh` prints `287 linked, 8 replaced, 18 new`.  `cd toy && LEAN_NUM_THREADS=4 lake build
MachToy +MachCSL.Power +MachCSL.Adequacy +MachCSL.WpAt +MachCSL.WpAtPromise
+MachCSL.WpMmodeDevDead` is green, 639 jobs.  There is no `sorry`, `admit`, `axiom`,
`native_decide` or raised limit.  The stage keeps its neighbour's `swp_run.memStop`, which turns
off no check.  The new files are `toy/MachCSL/WpMmodeDevDead.lean` (the accessor and the path)
and `toy/MachToy/UartStoreDead.lean` (the check); `toy/MachToy.lean` imports the second.  The
check is in `MachToy/` because it needs the toy's link.

## The accessor

```lean
def devWriteAUd (d : DevId) (off n : Nat) (w : BitVec (8 * n)) (Ψ : IProp GF) : IProp GF := iprop%
  |={⊤,∅}=> genDead genId ∨ ∃ s : DevSt d, devFrag d s ∗
    ⌜((devSig d).write s off n w).isSome⌝ ∗
    ▷ (∀ s' : DevSt d, ⌜(devSig d).write s off n w = some s'⌝ -∗ devFrag d s' ={∅,⊤}=∗ Ψ)

theorem devWriteAU_dead (d off n w Ψ) : devWriteAU d off n w Ψ ⊢ devWriteAUd d off n w Ψ
```

The dead answer is allowed only when the accessor is opened, which is where a client opens the
registry.  The rest of the accessor is `devWriteAU`'s.

## The path

Bottom-up, every statement is its neighbour's with `genDead genId ∨ (…)` around the callback's
first result, or with `devWriteAUd` for `devWriteAU`.

```lean
-- the hart's step; the one use of lwp_hart_step
theorem wpHartAt_lift_gen_dead (i c B cpu m) :
    (∀ tp g h, ⌜tp[i]? = some (Expr.hart genId cpu m)⌝ -∗ ⌜obsWf h g ∧ threadLive g genId⌝ -∗
      machInterp g.m ∗ obsAuth h ={⊤,∅}=∗
      genDead genId ∨ (⌜∃ m' σ', hartStep cpu m g.m m' σ'⌝ ∗ ∀ m' σ', … as wpHartAt_lift_gen …))
    ⊢ wpHartAt i c B cpu m

theorem wpHartIn_lift_paid_dead (i B cpu m) (hm : m ≠ .pure ()) :
    (∀ σ, machInterp σ ={⊤,∅}=∗ genDead genId ∨
      (⌜hartObsM cpu m σ = [] ∧ ∃ m' σ', hartStep cpu m σ m' σ'⌝ ∗
      ▷ ∀ m' σ', ⌜hartStep cpu m σ m' σ'⌝ -∗ £ 1 ={∅,⊤}=∗ machInterp σ' ∗ wpHartIn i B cpu m'))
    ⊢ wpHartIn i B cpu m

theorem swp_event_step_dead (cpu o k Φ) (hsil : ∀ σ, hartObs cpu o σ = []) :
    (∀ σ, machInterp σ ={⊤,∅}=∗ genDead genId ∨
      (⌜(∃ v σ', evStep cpu o σ v σ') ∨ (∃ σ', blockedStep cpu o σ σ')⌝ ∗
      ▷ ∀ σ', (∀ v, ⌜evStep cpu o σ v σ'⌝ -∗ |={∅,⊤}=> machInterp σ' ∗ swp cpu (k v) Φ) ∧
              (⌜blockedStep cpu o σ σ'⌝ -∗ |={∅,⊤}=> machInterp σ' ∗ swp cpu (.impure (.inl (.ok o)) k) Φ)))
    ⊢ swp cpu (.impure (.inl (.ok o)) k) Φ
-- swp_event_step_at_dead: the same at a term equal to the event

theorem swp_sail_mem_write_dev_dead (cpu req bytes tags pa hpa d off hdec hdev hn w' hv Ψ Φ) :
    devWriteAUd d off n w' Ψ ∗ ▷ (Ψ -∗ Φ (.Ok none))
    ⊢ swp cpu (LeanRV64D.ArchSem.sail_mem_write req bytes tags) Φ

theorem swp_checked_mem_write_dev1_M_dead (cpu dq c hok pa hpmp data d off hdec hio Ψ Φ) :
    mConf cpu dq c ∗ devWriteAUd d off 1 data Ψ ∗ ▷ (mConf cpu dq c -∗ Ψ -∗ Φ (.Ok true))
    ⊢ swp cpu (checked_mem_write (physaddr.Physaddr pa) 1 data … Privilege.Machine …) Φ

theorem execSpec_sb_dev_dead (cpu dq c hok pc npc₀ imm rs1 rs2 hrs1 hrs2 a v d off Ψ hdec hio hpmp) :
    execSpec cpu dq c c (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 1)) pc npc₀ npc₀
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
        devWriteAUd d off 1 (BitVec.extractLsb' 0 8 v) Ψ)
      iprop(gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗ Ψ)

theorem wpIn_m_sb_dev_dead [CurCtx] (B cpu dq c hok pc imm rs1 rs2 hrs1 hrs2 a v d off va haddr hdec hio hpmp Ψ) :
    Obl.fuels B hartLarge ∗
    instr pc false (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 1)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ ctxTok cpu curCtx ∗
    gpr cpu rs1 (DFrac.own 1) a ∗ gpr cpu rs2 (DFrac.own 1) v ∗
    devWriteAUd d off 1 (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen false) -∗ ctxTok cpu curCtx -∗
        gpr cpu rs1 (DFrac.own 1) a -∗ gpr cpu rs2 (DFrac.own 1) v -∗ Ψ -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu
-- wp_m_sb_dev_dead: wp_m_sb_dev with devWriteAUd, at the empty bill (wpLoop)
```

`wpHartAt_lift_gen_dead` refutes the dead answer where the proof has found the state at the
hart's generation, `g.gen = genId`.  It holds the generation's authority `genAuth g.gen` there,
and `genAuth_dead` turns `genDead genId` into `genId < g.gen`.  The step's other branch, the
passed generation, does not call the callback.

The counts, from `diff` against each neighbour:

| lemma | lines | neighbour | changed or added |
|---|---|---|---|
| `wpHartAt_lift_gen_dead` | 266 | `wpHartAt_lift_gen`, 262 | 3 changed, 3 added |
| `wpHartIn_lift_paid_dead` | 43 | `wpHartIn_lift_obs`, `wpHartIn_lift`, `wpHartIn_lift_paid`, composed | 5 added |
| `swp_event_step_dead` | 45 | `swp_event_step_dep`, 42 | 4 changed, 5 added |
| `swp_event_step_at_dead` | 10 | `swp_event_step_at`, 9 | 2 changed |
| `swp_sail_mem_write_dev_dead` | 59 | `swp_sail_mem_write_dev`, 54 | 4 changed, 5 added |
| `swp_checked_mem_write_dev1_M_dead` | 34 | `swp_checked_mem_write_dev1_M`, 33 | 3 changed |
| `execSpec_sb_dev_dead` | 70 | `execSpec_sb_dev`, 70 | 3 changed |
| `wpIn_m_sb_dev_dead` | 25 | `wpIn_m_ld_auv`'s pattern at a bill | new, 25 |
| `wp_m_sb_dev_dead` | 24 | `wp_m_sb_dev`, 24 | 2 changed |

About 560 of the file's 676 lines are copies of a neighbour.  About 45 are new: the accessor,
the passage, the dead cases and the rule at a bill.  The rest are comments.  The rule at a bill
has no neighbour of its own, because the byte store to a device existed only at the empty bill.

What M2f's change will ask.  M2f adds the floor's receipts to `wpHartAt` and to
`wpHartAt_lift_gen`.  `wpHartAt_lift_gen_dead` is a copy of that proof and unfolds `wpHartAt`,
so it must take the same change: carry the receipts through the step and extend them at a grant.
It is the only lemma here that sees `wpHartAt`'s inside.  The others go through
`wpHartAt_lift_gen_dead` and need nothing.  The fold below removes the copy.

## The check of item 3

`toy/MachToy/UartStoreDead.lean`, at the toy's hart instance (`ToyHart`).  The first UART's
invariant with a quarter of the mirror is another task's, so its side is a premise:

```lean
def uartSide (N : Namespace) (j : Nat) (w : BitVec (8 * 1)) (Ψ : IProp GF) : IProp GF := iprop%
  |={⊤, ⊤ \ ↑N}=> ∃ u : UartState,
    devShareAt MachGS.era (.uart .uart0) ¼ u ∗ ⌜u.wire.length + u.tx.length = j⌝ ∗
    (∀ u', ⌜Uart.writeN u 0 1 w = some u'⌝ -∗
      devShareAt MachGS.era (.uart .uart0) ¼ u' ={⊤ \ ↑N, ⊤}=∗ Ψ)

theorem uart0_writeAUd (N : Namespace) (hN : ↑(eraSpec genId).N ⊆ ⊤ \ ↑N)
    (k : OblId) (j : Nat) (p : Parent) (w : BitVec (8 * 1)) (Ψ : IProp GF) :
    genCert ∗ promRec k (Tag.sends j) p ∗ uartSide N j w Ψ ⊢
      devWriteAUd (.uart .uart0) 0 1 w iprop(Ψ ∗ promRec k (Tag.sends j) p)

theorem primary_sbA_dead [CurCtx] (B cpu dq z v N hN k j p Ψ) :
    toyText ∗ genCert ∗ Obl.fuels B hartLarge ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗
    pcIs cpu pcSbA ∗ ctxTok cpu curCtx ∗ gpr cpu 28#5 (DFrac.own 1) uartAddr ∗
    gpr cpu 7#5 (DFrac.own 1) v ∗ promRec k (Tag.sends j) p ∗
    uartSide N j (BitVec.extractLsb' 0 8 v) Ψ ∗
    ▷ (… at pcLiB … -∗ Ψ -∗ promRec k (Tag.sends j) p -∗ wpLoopB B cpu)
    ⊢ wpLoopB B cpu
```

The accessor works in six steps:

1. It opens the invariant's side at `⊤`.
2. It opens the registry at `⊤ \ ↑N`, from the certificate's record of the registry.
3. In the live case, the primary's record of `sends j` shows the promise registered
   (`get?_of_own`), and `j` is the next byte by the invariant's side.
4. `toyLink_store` joins the link's quarter with the invariant's into the half the step needs.
5. After the step, the half splits back and the link holds at the new state.  The registry
   closes at the same tags, and the invariant takes its quarter back.
6. In the dead case the accessor answers `genDead genId` at once, and leaves the invariant and
   the registry open.  That is sound because the rule refutes the answer and never continues
   from it.

`primary_sbA_dead` uses the accessor in the primary's first byte store at a bill.  The primary
gets the certificate in front of the step from `wpHartIn_cert` (task M2d).  Both lemmas print the
standard three axioms; `primary_sbA_dead` also prints the main tree's `bv_decide` certificates of
the byte store.  The invariant's side asks of the pinned invariant three things:
- it opens at a namespace apart from the era's group;
- it holds a quarter of the mirror at a state whose next byte is the one the primary stores;
- it takes the quarter back at the new state.

## The fold

To have the dead case with no variant:

1. **`wpHartAt_lift_gen`** (`toy/MachCSL/Wp.lean`).  Its callback's first update becomes
   `={⊤,∅}=∗ genDead genId ∨ (…)`.  The proof gains the three lines of the dead case in the
   live branch.  Every caller then answers with `iright`.  There are five, in `Wp.lean`,
   `WpAt.lean`, `WpAtThread.lean` and `WpAtWait.lean`.  Instead, the old statement can stay as a
   three-line wrapper.
2. **The lifting and event rules** (`wpHartIn_lift_obs`, `wpHartIn_lift`, `wpHartIn_lift_paid`,
   `swp_event_step_dep`, `swp_event_step_dep_lc`, `swp_event_step`, `swp_event_step_lc`,
   `swp_event_step_at` in `Wp.lean`) pass the alternative down.  Each change is one `imod` pattern
   and one `iright`.  Alternatively, only the ones a dead-answering leaf uses get it, beside the
   old forms.
3. **The main tree's `devWriteAU` and `devReadAU`** (`MachCSL/SmodeDevDefs.lean`, a linked
   file) gain the alternative `genDead genId ∨ …`.  Their leaves `swp_sail_mem_write_dev` and
   `swp_sail_mem_read_dev` (`MachCSL/WpSmodeDev.lean`) gain the dead case, five lines each.  The
   stages and execute-stage facts pass the accessor through and do not change.  Every client
   that builds the accessor answers with `iright`, for example `uart_thr_au` and `uart0_thr_au`
   (`toy/MachToy/Devices.lean`), the pinned UART's and the disk's.
4. **What is left of `WpMmodeDevDead.lean`**: `wpIn_m_sb_dev`, the byte store at a bill, which
   belongs beside the other rules of `WpAt.lean`.  `devWriteAUd` becomes `devWriteAU`,
   `devWriteAU_dead` becomes the identity, and the rest is deleted.

## What was refuted

Nothing.  No existing statement changed, and every lemma of the path is its neighbour with one
case added.  Two points stand beside that:
- `wpHartIn_lift_paid_dead` composes three neighbours' proofs in one lemma, rather than copying
  each.
- The rule at a bill is new, because the byte store to a device had no rule at a bill to copy.

The check needed no lemma of a new kind: the registry's `registry_acc` and `get?_of_own`, and
G2's `toyLink_store`, as they are.  The word store and the reads follow the same pattern.  The
toy needs the byte store only: the primary's three bytes to the first UART.  Its poll of the disk
reads through the disk's invariant, which is in no link.
