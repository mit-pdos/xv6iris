# Target 1: every secondary hart leaves its boot spin

Written 2026-11-05 by the integrator session of lane `xv6-liveness-spec` (milestone C4), for the
session that will prove the first liveness theorem once Lantana's fairness extension exists.  The
image facts are the read-only investigation `c4-image-report.md` beside this file; the statement's
Lean names are those of `MachCSL/Liveness/Spec.lean` (its `Target1` section).  Every `file:line` is
against `lean-lantana` at `a9dc2acac` plus this lane's commits; re-verify any you rely on.

## The statement

Every secondary hart that stands at the spin's load of `started` eventually stands past the spin,
or the power is cut first.  Over MachCSL's runs this is one component of `xv6EraLive` per secondary
hart `x` (`Spec.lean`, section 9, namespace `Fairness.Spec.Target1`): the trigger `atSpinLoad x`
holds of a configuration in which some position holds a live hart `x` at its memory-read node
(`Fresh.atLoad`'s shape, `.hart gen x (.impure (.inl (.ok (.memRead req))) k)` with `threadLive`)
with a plain 4-byte request at `startedAddr = 0x8000a400`, the flag's address, and the hart's
program counter at `spinLoadPC = 0x80000ee4`, the load's address; the goal `pastSpin x` holds when
hart `x`'s program counter is `afterSpinPC = 0x80000eee`, the first instruction after the loop,
which only the branch's fall-through reaches.  `T1 x` is the component `⟨atSpinLoad x, pastSpin x⟩`
and `components` lists it for every hart other than `primary` (hart 0).  The theorem to prove is

```
theorem target1 (img : Nat → BitVec 8) (σ : Nat → Cfg) (x : CPU) (hx : x ≠ primary) :
    Hyps img σ → PrimaryStores σ → StartedOnce σ → EraLive (atSpinLoad x) (pastSpin x) σ
```

with `PrimaryStores` and `StartedOnce` the two kernel-side facts of §3, stated as run predicates in
this lane (PLAN §2 D3) and discharged by the kernel proof later, and `img` the disk image, a
parameter of the bundle because the closed adequacy theorem's `fsImgDisk` is `Xv6/`'s.  The list
form the plan asks for, `xv6EraLive img components σ`, follows from the per-hart theorem by
`xv6EraLive_of_target1`; that it typechecks against `Hyps` is the lane's acceptance, and xv6's
instance is `xv6EraLive fsImgDisk components σ`, stated on the `Xv6/` side when the proof begins.

## 1. The target in the image

The image (xv6-riscv `b72cbac1`, branch `verified`) has the spin as four instructions, one cycle
each, from `main+0x16` to `main+0x1e`, and the primary's store as a fence and a store at
`main+0xac` and `main+0xb0` (`Xv6/KernelImage.lean:2746-2752`, `:2826-2828`).

| what | address | instruction | notes |
|---|---|---|---|
| `started` | `0x8000a400` | 4-byte `.bss` word | `MachCSL.KA.«started»` (`KernelImage.lean:18517`); 1 KiB aligned; no data row (`.bss` is zero) |
| the load | `0x80000ee4` (`main+0x16`) | `lw a5,0(a4)` | `Read_plain`, 4 bytes, so `akPlain`; `a4` set at `main+0x0c`/`+0x10` and never written in the loop |
| the acquire | `0x80000ee6` (`main+0x18`) | `fence r,rw` | inside the loop, after every load |
| sign-extend | `0x80000eea` (`main+0x1c`) | `sext.w a5,a5` | registers only |
| the branch | `0x80000eec` (`main+0x1e`) | `beqz a5, main+0x16` | back to the load while the value is 0 |
| after the loop | `0x80000eee` (`main+0x20`) | `jal cpuid` | reached only by the branch's fall-through |
| the release | `0x80000f7a` (`main+0xac`) | `fence rw,w` | hart 0 only |
| the store | `0x80000f7e` (`main+0xb0`) | `sw a4,0(a5)`, `a4 = 1` | the flag's only writer in the image |

Three facts of the model matter.  A plain load is never a blocked retry (`blockedStep`,
`MachCSL/Lang.lean:530`, blocks stores and exclusive reads only), so the spinner's load always
completes in its cycle and harts progress is not needed.  The load's cycle reaches the memory-read
node exactly once (the only other read of the cycle is the instruction fetch, which is not plain),
so `atSpinLoad x` holds once per iteration.  The secondary runs untranslated until its own `kvminithart`, so
the request's physical address is the flag's.

## 2. Why these predicates

`atSpinLoad x` names the load's cycle by the thread's expression and the `PC` register together:
the expression says the hart is at a plain read, the `PC` says which one.  The image has no other
load of the flag, but stating the `PC` is cheaper than proving that.  `pastSpin x` names the
fall-through address because it is a one-shot fact: the hart reaches `main+0x20` exactly once per era, and
"`PC` outside the loop" would also hold before the spin.  Neither predicate names the era: if the
power is cut between the trigger and the goal, `EraLive`'s escape `off` is already the witness, and
a later era's hart `x` reaching `main+0x20` is not claimed to be the same hart.

## 3. The proof's shape

Each step says what holds, why, and what it uses.  The hypotheses are the bundle `Hyps img σ`
(`Spec.lean`: a run of the pool, the boot configuration with the disk image `img`, fair scheduling
of every live thread, the five strong assumptions, the MMIO discipline while a disk request is in
flight) and the two kernel-side facts.

1. **The primary stores the flag.**  From the boot configuration hart 0 runs `main`'s initialisation
   and reaches the store at `main+0xb0`; this is itself a liveness property of a long path (`kinit`'s
   free-range loop, `userinit`, the disk's initialisation with its own waits), so this lane states it
   as the hypothesis `PrimaryStores σ`: whenever the power is on and the flag is unstored, the
   flag's history later holds the entry "hart 0 stored 1 at store-order position `t`", or the power
   is cut first.  It uses nothing of the spinner.  Its discharge is a target of its own, the
   primary's path, which the obligation logic will prove as hart 0's obligation.
2. **The store's position is a fact of the history.**  Once stored, the entry `⟨t, hart 0, 1⟩` sits
   above the boot image's zero in the word's history and nothing else does: `StartedOnce σ` says
   every entry is the image's or the primary's (the image has one writer, and hart 0 runs the store
   once), and the history only grows within an era.  In the logic `t` is the persistent
   `startedIdx γ t` of the armed invariant (`Xv6/StartedInv.lean:124-131`), and `t ≤ top` from then
   on.
3. **The spinner keeps coming back to the load.**  From the trigger at `n`, suppose the hart has
   not reached `main+0x20` and the power is on.  Each of the loop's four cycles is finite
   (`Cycle.boundary_or_dead_or_retry`), the hart's steps are never blocked retries here (a plain
   load, a fence, two register instructions), and fair scheduling (`Hyps.sched`) gives the live
   hart another step whenever it waits; so after a bounded number of its own steps it is at the
   load again with `PC = 0x80000ee4`, or it has died, or it has left the loop.  This is premise (i)
   of the strong-fairness rule: the waiting predicate persists until the goal or a cut.  It uses
   fair scheduling and the finiteness of cycles.
4. **The visibility assumption delivers the store.**  While the spinner loops, every visit to the
   load is an attempt of the pair `Fresh i t a` with `a = 0x8000a400` and `i` the hart's position:
   `Fresh.enabled i t a` is "at a plain load covering `a`, and `t ≤ top`", which step 2 gives.
   Infinitely many visits are infinitely many attempts, so `Hyps.fresh` (`Fresh.SF i t a σ`) gives
   a hit: a load whose view `v` is at or past `t`, read off the post-state as the hart's coherence
   floor of `a` (`Fresh.grant`).  This is premise (iii), the re-enabling: the spinner re-enables
   its own attempt by looping, and the counter the assumption yields (`Fresh.counter_of_sf`) bounds
   the misses, which is what the thread's induction runs on.  It uses the visibility assumption for
   the one byte `a`; a load reads every byte of its footprint at one view, so one byte suffices.
5. **The load that sees the store reads `1`.**  The word's history is the single entry at `t` over
   the zero tail (step 2), and a read at view `v ≥ t` by a hart other than the writer returns the
   newest visible entry, which is `1` (`WordHist.read_cases_floor`; in the logic `started_readAUr`'s
   `startedSeen` with `w = startedSet`, `Xv6/StartedInv.lean:223`, `:260`).  The hart's floor
   receipt for `a` at `v` is minted by the bridge `memModel_load_floor` (`MachCSL/Wp.lean`), and
   `t ≤ v` is the grant.  This is premise (ii): the action achieves the goal's precondition.  It
   uses `StartedOnce` and the memory model's read rule.
6. **The hart leaves the loop.**  With `a5 = 1` the fence and the sign-extend keep the value, and
   the branch at `main+0x1e` falls through to `main+0x20`: three more cycles, each finite, each
   scheduled by fair scheduling, and the goal `pastSpin x` holds at the boundary after the branch.  It uses
   fair scheduling and the image's instruction rows.
7. **The escape.**  At every step above the power thread may cut; then `off` holds at that position
   and `EraLive` is satisfied.  Nothing is promised about how far the spinner got before the cut.

Judgment: the proof is the strong-fairness rule of `fairness-formulas.md` §7.3 with `P` = "hart `x`
is in the loop (its `PC` is one of the four addresses) and has not read `1`", `A = Fresh i t a`,
`Q` = "the hart's `a5` is `1` at the branch, or it is past the loop", plus the bounded laps of steps
3 and 6.  The steps that need a program logic are 3 and 6 (the laps, by the hart's fuel) and 5 (the
value read, from the invariant); steps 1 and 2 are hypotheses here.

## 4. The hypotheses, by name

| hypothesis | where | used by step | status |
|---|---|---|---|
| `Hyps.run` (`PoolRun σ`) | `Spec.lean` | all | the machine's |
| `Hyps.boot` | `Spec.lean` | 1 | the machine's |
| `Hyps.sched` (`FairSched σ`) | `Spec.lean` | 3, 6 | the base assumption |
| `Hyps.fresh` (`∀ i t a, Fresh.SF i t a σ`) | `Spec.lean`, `Fairness.lean` 6.3 | 4 | the visibility assumption, used at one byte |
| `PrimaryStores σ` | this document; `Spec.lean` `Target1` as a run predicate | 1 | kernel-side (D3), to be discharged by the primary's own liveness target |
| `StartedOnce σ` | this document; `Spec.lean` `Target1` | 2, 5 | kernel-side (D3); the image's one writer and the safety invariant's armed arm give it |
| the image rows of §1 | `Xv6/KernelImage.lean` | 3, 5, 6 | facts of the image, read through `Kernel.textTree` |

Not used by T1: `Hyps.tick`, `Hyps.arm`, `Hyps.hart`, `Hyps.dma`, `Hyps.stores`.  That is the
point of the choice: T1 exercises fair scheduling, one strong assumption, an obligation of another
hart, the visibility receipt and the era escape, and nothing of the devices.

`PrimaryStores σ` is itself an era-liveness component: whenever the power is on and the flag is
unstored, it is stored later or the power is cut (`EraLive (fun c => powerOn c ∧ ¬ ∃ t, flagStored
t c) (fun c => ∃ t, flagStored t c) σ`, where `flagStored t c` says the history of the flag's first
byte in `c.2.m.mem` has hart 0's entry at store-order position `t` with the low byte of `1`).
`StartedOnce σ` says that at every position where the power is on, every entry in the history of
each of the flag's four bytes is one of two: the boot image's, at position 0 with that byte of `0`,
or hart 0's, at a positive position with that byte of `1` (`OnceAt`).  The first kind cannot be
left out: every byte's history begins with the boot image's entry, and `.bss` is zero, so "every
entry is the primary's" would be false on every run (C4's finding against the brief).  Under
`StartedOnce` a stored flag sits at a positive position (`flagStored_pos`); at every power-on the
flag is unstored and `OnceAt` holds (`not_flagStored_of_bootFacts`, `onceAt_of_bootFacts`), so
neither fact excludes a run at its boot.  Getting "a read at a view at or past `t` reads `1`" from
`OnceAt` also needs the histories' positions to descend, the memory's well-formedness (`histOk`,
inside `mmOk`), which the logic's state interpretation carries.

## 5. The Lantana rules the proof will consume

The names below are the Lantana fairness lane's (`../lantana-fairness/PLAN.md`, decisions D2 to D6;
not yet built) and MachCSL's (built).  Where a rule is planned, its status says so.

1. **The fairness witness for the visibility pair** (planned, lane `lantana-fairness` M4).  The pair
   is declared in the registry (`FairDecl`, D2) as `(Fresh.enabled i t a, Fresh.grant i t a)`.  The
   spinner allocates the witness at a user round once `t` exists (step 2), at the current counter
   as bound; the per-language attempt lemma says the plain-load leaf's step is an attempt of the
   pair when the request covers `a`; the step rule (D4) at the load yields either one credit, the
   bound dropped by one, or the discharge with `⌜Fresh.grant c c'⌝`, the hart's own step after which its floor of `a` is at
   or past `t`.  The
   `wit_fuels` package over the witness is what the Löb induction of step 3 consumes: each credit
   pays the lap back to the load.  The trace-side counter the witness's lower bound tracks is
   `Fresh.counter_of_sf`'s (`Fairness.lean`), under adequacy's hypothesis `Fresh.SF`.
2. **The obligation witness on the primary** (existing, Lantana's `owit`: `Lantana/BaseLogic/Model/
   OWit.lean` `bound`, `cred`, `credOwn`; `Lantana/BaseLogic/Witness.lean`).  Hart 0 owes "the flag
   is stored" from boot; the spinner holds a witness on that obligation while `t` does not yet
   exist (step 1), the inner induction of `fairness-formulas.md` §7.4's row "stores become visible":
   the spinner's lap burns its fuel while the attempt condition is off, and the primary's measure
   drops at the primary's steps.  `PrimaryStores σ` is what that obligation's discharge gives at the
   trace level.
3. **The step rule minting the receipt** (existing at the bridge, `memModel_load_floor`,
   `MachCSL/Wp.lean`; the leaves are the leftover R1 of `../xv6-liveness-now/audit-2026-11-05.md`).
   At the hit the environment mints `floorLb cpu a v` with `t ≤ v`; `memModel_floorLb` reads it
   back against the machine.  The spin's actual leaf is `wp_s_lw_aur` (`MachCSL/WpSmodeFenceFloor.
   lean:515`) over the accessor `readAUr`, which today hands `rviewLb cpu t` through `startedSeen`;
   the liveness proof needs the leaf, or the accessor, to hand the receipt under a view tied to the
   grant.  This is a theorem-level change outside the trusted base (theorems are not pinned) and
   outside this lane.
4. **Fair scheduling with the exemption** (planned, D6): the power thread is exempt; MachCSL's
   `FairSched` of `Spec.lean` is the trace-level form.
5. **The era sweep** (open design, `fairness-report.md` §5): the `PowerOff` rule discharges the
   era's obligations, which is how step 7's `off` meets the logic's discharge condition.

## 6. What the safety proof already gives

`Xv6/ProofMainSecondary.lean` proves the secondary's `main` safe with the spin by Löb induction
(`ms_spin`, `MainSecondaryParts.lean:171-233`): each round opens `startedInv` through
`started_readAUr`, and on the value `1` it turns the read receipt into the hart's floor with
`wp_s_fence_r_rw_floor` and absorbs the primary's deposit (`started_absorb`).  It has no count of
iterations, no escape and no assumption, because safety needs none.  T1's proof keeps the invariant
and the accessors unchanged and adds, around the same induction, the fairness witness (item 1), the
obligation witness on the primary (item 2) and the receipt at the hit (item 3).  The stale doc
comments the investigation found (`StartedInv.lean:5-10`, `SpecMainSecondary.lean:7-13`, the
immediates in `MainSecondaryParts.lean` and `MainStarted.lean`) describe an older `main.c`; the
proofs use the current image.

## 7. What this lane leaves

The component and the two kernel-side predicates typecheck in `Spec.lean`; nothing of §3 is proved
here, by the plan.  The next targets reuse the vocabulary: T2 (the scheduler runs infinitely often)
adds the tick assumption and the primary's path; T3 (every UART byte reaches the wire) adds the
transmit arm; T4 (every disk request completes) adds the gates, `DiskProtocol.lean`'s facts and
`Dma.SF`.
