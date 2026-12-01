# R3 — xv6's temporal specification, and the kernel changes it requires

Report 3 of 4 (2026-10-17; revised 2026-10-18 after review, `reviews/R3-review.md` and
`reviews/README-and-cross-review.md`; revised 2026-10-23 after the model bump,
`reviews/2026-10-23-model-bump-catch-up.md`: the kernel pin is unchanged, so every `KI:` fact stands;
what changed is the model's WFI wake, its A/D update and the trusted-base check, R2 §5.2).  Status: the specification is designed (Lean-shaped, not yet
compiled against the wrapper; a name marked *proposed* does not exist in any tree yet); the kernel
analysis is read off the checked-in disassembly and the contracts (the kernel source, the
cross-compiler and QEMU are absent from the container, so every "shifts"/"frame" statement about
the rebuilt image is a judgment until S-B).  Evidence base: `archive/toplevel-spec.md` (the
specification as first written, with corrections below), `archive/challenges/xv6.md` (the wait
inventory and the ten kernel-side cards), `archive/fairness.md` §2 (with corrections),
`archive/challenges.md` §2.  Kernel pin: xv6-riscv `b72cbac1`, branch `verified`
(`Xv6/KernelImage.lean:1`).  "Judgment:" marks an estimate; `KI:n` is a line of the disassembly
`Xv6/KernelImage.lean`.

Contents: 1 goal · 2 today's theorems · 3 the target shape · 4 the specification, component by
component · 5 the kernel as it is: facts that matter · 6 kernel changes · 7 the kernel-bump
pipeline · 8 plan · 9 decisions · 10 open questions.

---

## 1. Goal

State the desired top-level specification of xv6 as **one temporal property of every fair
behaviour** of the machine, `xv6Spec := Safety ∧ₜ Liveness`, such that three of today's five closed
theorems are `Safety`'s conjuncts (`userProof` is an ingredient and `unionSyncCutNeg` stays a
separate, non-behaviour statement) and the liveness fragment says, in OS-textbook terms, what xv6
promises (the console drains, the boot banner appears, the secondary harts start, a typed line is
answered, runnable processes run, interrupts are handled, acquires return, the clock advances,
system calls return unless legitimately waiting); and determine precisely which **modifications of
the xv6 kernel** are necessary for these properties to be true in the model, which are merely
convenient, and which should not be made.

**Non-goals.** The proofs (R4 and the stage plan). Bounded latency (no real-time claims).
Hyperproperties (noninterference stays a separate theorem derived from the single-trace ledger).

---

## 2. Today's theorems (the safety fragment)

Five closed theorems, all "for every finite run" of the whole machine from the initial state
(`Xv6/LinkSystemAdequacyClosed.lean`, `Xv6/SystemAdequacy.lean`): `xv6FsAdequacy_closed`
(durability: the disk always recovers to a file system; trace-blind), `unionAdequacyClosed` (the
one trace specification: under the console discipline the transcript so far is explained by the
union line model, `unionPhiSync`, a prefix relation with a boot-state chain through the last
completed `sync`), `userProof : USER` (an ingredient, not a trace property), `unionSyncCutNeg` (a
disciplined transcript is no run's history), `xv6NiAdequacy` with its two-run corollaries.  All are
proved through Iris's `wp_strong_adequacy_gen` with the observation list.  The audit
(`tools/audit/baseline.json`, 13 theorems) allows exactly `propext`, `Classical.choice`,
`Quot.sound` outside the `bv_decide` certificate family (`<decl>._native.bv_decide.ax_*`, counted
and shape-checked, not pinned by name), and exactly three `opaque`s in every cone
(`xv6_resv_matches`, `xv6_resv_is_valid`, `bootImageSealed`).

---

## 3. The target shape

A `TrProp` over Lantana traces of the wrapper language (R2 §4): a position is a finite prefix of a
run with its observation history `h` in the state, so today's predicates embed as `□ₜ` and the
finite-run theorems are the `□ₜ` fragment.  Liveness is `□ₜ (trigger →ₜ ◇ₜ (response ∨ₜ escape))`
(response properties), `◇ₜ B`, `𝒰ₜ` where order matters, `□ₜ ◇ₜ` for "infinitely often".

**Hypotheses of the final theorems**: the initial state (as today); Lantana's behaviour and
scheduling-fairness premises; the oracle predicates `FairEnv orc` (R2 §4.5) and `NoCut orc`
(S-A's first statements) or `FinitelyManyCuts orc` (final).  Per R1-D2 the trusted statements stay
in oracle form; with the planned `fairScheduling_iff_infOften` (R2 B1, *proposed*; sound because
wrapper threads never become values) they read uniformly as "every hart, device choice and tick
recurs infinitely often".

**Escapes** (the disjuncts a response may take instead of the promised one):

| escape | atom | why |
|---|---|---|
| `off` | `powerOn →ₜ ⌜False⌝ₜ` | a power cut discharges every promise of the era; the cut-tolerant form `□ₜ (powerOn →ₜ ◇ₜ (goal ∨ₜ off))` with the pure lemma `cutTolerant_elim` (`probes/Probe.lean`) |
| `gone a` | the address space exited or was killed | kill/exit end a system call without a return; a *successful* `exec` also reads as `gone a` of the old root under the `satp` vocabulary (R3-D5) |
| `tainted` | `¬ lmDisc ulmG s.h` | the console input broke the discipline (an inadmissible line may legitimately block the shell forever); persistent along a trace once `lmDisc_prefix : h' <+: h → lmDisc h → lmDisc h'` is proved (S-A; `lmDiscInput_prefix` and `lmAltsOk_prefix` exist, `lmD4` and `inPres` need theirs) |
| `panicked` | `∃ c, KA.«panic» ≤ pc c ∧ pc c ≤ KA.«panic» + 0x26` ("some hart has entered `panic`"; `KI:1455–1473`) | 14 `panic` call sites are live in the contracts (§5); this fork has no `panicked` flag and the panicking hart keeps its locks.  The entry form is chosen over "pc at `panic`'s `j .`" because reaching the `j .` needs `panic`'s two `printk`s to complete (`pr.lock`, UART1's THRE), i.e. `printk`'s own liveness |
| `outOfMemory` | `st fun s => kmemFreelist s = 0` (the `kmem.freelist` word, `kmem` + 24, which `kalloc` tests under `kmem.lock`) | admitted anywhere by `kalloc`'s contract; `init`'s failed `fork` panics, a failing `exec("sh")` restarts forever.  The archive's "kalloc returned 0 on the path" is an event, not a state atom (the wrapper state has `g`, `h`, `orc`, …; `h` records only power, UART and user-boundary events).  Vacuity hazard: an empty free list with no failing allocation also discharges the promise; the alternative is a wrapper ghost outside the observation alphabet, which enters the statement cone (sub-decision of R3-D3) |

**Antecedents** (conditions on the environment or on other processes, stated inside the property
as atoms, never as hypotheses the `lWP` proofs could not use):

- **`inputQuiet`** — input eventually stops: `st fun s => EventuallyAlways (· % 3 ≠ 1) (s.orc.dev
  (era s) (.uart 0) .uartArm)`, R2 §4.7's predicate read off the oracle in the state (a tail
  property, so the same on every suffix of the era's stream).  Why: continuous input captures a
  hart in `uartintr`'s drain loop with interrupts off (SEI outranks STI), and the drain loop exits
  only when that hart's `LSR` read sees `DR = 0`; under weak fairness the demon may schedule that
  read exactly when a byte has just arrived, so "input pauses infinitely often" and "FIFO empty
  infinitely often" are both satisfied by behaviours with permanent capture.  Only finitely many rx
  deliveries (this atom) or R2's E1 gate end the capture.  Which components need it is said at each
  definition (§4).
- finitely many competing processes use the console, the file system, the log, the disk, a
  sleeplock, **or the same pipe end** during the wait (the broadcast waits are unfair; `piperead`/
  `pipewrite` wake all sleepers on `&pi->nread`/`&pi->nwrite`, `consoleread`'s sleepers on
  `&cons.r` likewise);
- a pipe peer keeps reading, writing or closes; a child exits; a line arrives.

---

## 4. The specification, component by component

Conventions: `st φ := TrProp.state (fun s _ => φ s)`; `cur s := openSeg s.h` (this era's console
I/O); `wire s := obsWire .uart0 (cur s)`; `input s := consIns (cur s)`.  Lantana's `∀ₜ` is a plain
binder (`TraceProp.lean:93–101`), so membership is written `∀ₜ x, ⌜x ∈ S⌝ₜ →ₜ …`.

**Safety** (today's theorems as invariants):
```lean
def Safety : LTr := □ₜ st fun s => obsWf s.h s.g ∧ xv6TracePure fsimgCov fsimgSb.sbLogstart s.g ∧
                                  unionPhiSync s.h ∧ xv6NiPhi s.g s.h
```
plus never-stuck, which is Lantana's `safetyIris` (`Lantana/Trace/Adequacy/Safety.lean:53`) through
`lwp_adequacy_safety`.

**Boot** (corrected: the kernel banner is on UART1; the console carries `init: starting sh` and the
prompt).
```lean
def bannerOut : LTr := st fun s => bannerBytes <:+: obsWire .uart1 (cur s)   -- bannerBytes *proposed*: "xv6 kernel is booting\n" from .rodata
def prologueOut : LTr := st fun s => ∃ ps, (∀ a ∈ ps, a < proAlts.length) ∧ proDone ps ∧ proOf ps <+: wire s
def BootLive : LTr := □ₜ (powerOn →ₜ ◇ₜ (prologueOut ∨ₜ outOfMemory ∨ₜ off))   -- first: ◇ₜ bannerOut, then ◇ₜ prologueOut
```
`BootLive` deliberately has no `panicked` escape: R3-D3 refutes the boot-path arms one by one
(`fsinit`'s magic test, `forkret`'s boot `exec`, `kexec`'s `loadseg`, `iget`/`bget`/`ilock`/
`dirlookup` on the `/init` → `sh` path, `kexit`'s `init exiting`).  The guard on `ps` is kept
unless `proOf`/`proDone` are shown total on out-of-range indices (`Xv6/EchoDisc.lean:182–198`).

**Secondary harts start** (L3): hart 0's `started` store reaches every other hart's plain-load spin
(`lw; fence r,rw; sext.w; beqz`, `KI:2746–2751`); rests on the view floor (R2 §4.1).
```lean
def allStarted : LTr := st fun s => ∀ c : CPU, pastStartedSpin (pc s c)   -- pc beyond KI:2751's loop
def SecondariesLive : LTr := □ₜ (powerOn →ₜ ◇ₜ (allStarted ∨ₜ off))
```

**Console device** (the first Lantana theorem): accepted bytes reach the wire.
```lean
def ConsoleLive : LTr := □ₜ (∀ₜ n, st (fun s => n ≤ accLen s) →ₜ ◇ₜ (st (fun s => n ≤ wireLen s) ∨ₜ off))
```
(`accLen` reads the device, which `PowerOn` resets; whether the `off` disjunct suffices across a
cut or an era-relative form is needed is open question 8.)

**The shell answers** (the liveness twin of `unionPhiSync`): after `k` complete lines are typed in
this era, some session of the first `k` lines consistent with the whole history is on the wire;
with `Safety`'s prefix relation and the existing determinacy lemma (`LineModelSeal.lean:88`,
`lmAltsOk_prefix`) the wire *converges* to the model's transcript.
```lean
def answered (k : Nat) : LTr := st fun s => ∃ W, unionPhiSyncBody s.h W ∧ ∃ w, W.getLast? = some w ∧
  ∃ ps cs, lmProOk ulmG ps cs k ∧ lmAltsOk ulmG w.1 (inputThrough (input s) k) cs ∧
    lmSess ulmG ps cs w.1 (inputThrough (input s) k) <+: wire s
def ShellLive : LTr := □ₜ (∀ₜ k, lineTyped k →ₜ ◇ₜ (answered k ∨ₜ tainted ∨ₜ panicked ∨ₜ outOfMemory ∨ₜ off))
```
Out-of-memory, exec failure and the fork panic are alternatives *inside* `lmSess` where the model
admits them; the escapes cover the paths the model does not (the resource panics of `bget`/`iget`
reachable from user code, `init`'s death).  `ShellLive` needs no `inputQuiet`: under `lmDisc` the
user types the next line only after output that the captured hart's own `consoleintr` echo, or the
process stuck on that hart, must produce, so a capture ends before the next trigger (judgment; the
proof will confirm).

**Kernel-level, program-independent** (any user code):
```lean
def SchedLive   : LTr := □ₜ (∀ₜ j : Fin NPROC, runnable j →ₜ ◇ₜ (running j ∨ₜ panicked ∨ₜ off))
def IntrLive    : LTr := □ₜ (∀ₜ src, ⌜src ∈ wiredSources⌝ₜ →ₜ inputQuiet →ₜ pending src →ₜ
                               ◇ₜ ((pending src →ₜ ⌜False⌝ₜ) ∨ₜ panicked ∨ₜ off))
def LockLive    : LTr := □ₜ (∀ₜ c lk, spinning c lk →ₜ ◇ₜ (holds c lk ∨ₜ panicked ∨ₜ off))
def TimerLive   : LTr := □ₜ (∀ₜ t, inputQuiet →ₜ ticksIs t →ₜ ◇ₜ (ticksIs (t+1) ∨ₜ panicked ∨ₜ off))
def SyscallLive : LTr := □ₜ (∀ₜ a n, openCall a n →ₜ inputQuiet →ₜ wakeCond a n →ₜ
                               ◇ₜ (returned a ∨ₜ gone a ∨ₜ panicked ∨ₜ off))
```
Atoms for the ticket lock (§6): `holds c lk := the owner word of lk = &cpus[c]` (observable; what
`release` resets); `spinning c lk := pc c in acquire's `lw now; fence; bne` loop with the lock in
its register` (the register is fixed by S-B).  Where `inputQuiet` is and is not needed:
`TimerLive` (only hart 0 increments `ticks`, `KI:7206`, and a captured hart 0 never takes its timer
interrupt) and the `pause`/`uptime` rows of `SyscallLive` need it; `SyscallLive` needs it in general
because a process whose kernel thread is on the captured hart (e.g. in `fileread` before
`consoleread` takes `cons.lock`) never returns; `IntrLive` carries it because the PLIC's target hart
is an oracle choice and the captured hart neither takes nor completes other sources — if S-D
confirms that `plicinithart` enables every wired source on every hart, `FairPlic` delivers to an
uncaptured hart and the atom can be dropped from `IntrLive`.  `SchedLive` does not need it (any
uncaptured hart's scan dispatches, and NCPU = 8), nor does `LockLive` (a hart is uninterruptible
from `push_off` to `release`, so neither a ticket holder nor a hart ahead in the ticket order can be
captured).  `SchedLive` has no "ceases to be runnable" disjunct: within an era RUNNABLE leaves only
to RUNNING (`scheduler` is the only RUNNABLE → RUNNING writer; `kkill` writes RUNNABLE only over
SLEEPING; `freeproc` only over ZOMBIE), a kernel invariant S-D states as a lemma; `off` covers the
era reset.

The system-call table (`wakeCond a n`; corrected rows marked):

| class | wake condition (antecedent) |
|---|---|
| `getpid`, `uptime`, `fork`, `sbrk`, `exec`, `open`, `close`, `dup`, `mknod`, `mkdir`, `link`, `unlink`, `chdir`, `chroot`, `fstat`, `pipe`, `kill`, `seccomp`, `sync` | **corrected**: for the file-system calls, "finitely many competing processes use the file system / the log during the call" (sleeplocks, `begin_op`, the disk descriptors and `sys_sync`'s quiescence wait are broadcast waits that an unbounded competitor can win forever); `uptime` and `pause` need the ticket lock (today `tickslock` can be lost to `clockintr` forever) and `inputQuiet` (hart 0) |
| `write` to the console | **corrected**: "finitely many other console writers" (`uartwrite`'s per-byte race) |
| `write` to a file / a pipe with a reader | the file-system antecedent; for a pipe: the reader keeps reading or closes, **and finitely many other writers of the same pipe** (the wake on `&pi->nwrite` is a broadcast) |
| `read` from the console | **corrected**: a line arrives (`\n` or `^D`) and finitely many other console readers; the component-level `inputQuiet` replaces the archive's "input then pauses", which does not suffice (§3) |
| `read` from a pipe | the peer writes or closes, **and finitely many other readers of the same pipe**; `read(fd, buf, 0)` blocks (a kernel defect; the antecedent masks it) |
| `wait` | a child exits (or none: returns at once) |
| `pause n` | the tick oracle (hart 0's) and `inputQuiet` |
| `exit` | never returns: `◇ₜ (gone a ∨ₜ panicked ∨ₜ off)` — `init`'s exit reaches `kexit`'s live `init exiting` arm |

Under the table: the union lines have one reader and one writer per pipe (`Xv6/UnionDisc.lean`),
so the pipe antecedents are vacuous there; they matter for the generic theorem.  A successful
`exec` frees the old root page, so its response is `gone a` of the old root (or restate over the
NI ledger's `(era, pid)`, R3-D5, which also removes the root-reuse caveat).

**Dispatch and the clock.** `SchedLive` rests on a timer: the hart that parked the process scans
every slot each pass after its timer interrupt, and so does every other idle hart; there is no
inter-processor interrupt on `wakeup`.  Since the 0.16 bump the model's `wfi` wakes on any pending
enabled interrupt including the PLIC pins (R2 §2, §5.2), so an external interrupt targeted at an
idle hart also ends its park, but a `wakeup` raises none, so the timer stays the guarantee for
dispatch; *delivery* (`IntrLive`) no longer needs any idle hart's tick.  The driver may also force a
parked hart out of `wfi` (`riscvStep tick ew`, a demonic choice): a proof may neither assume it nor
assume it never happens, and with `TW = 0` (a kernel invariant, `smFacts`) the forced-out `wfi`
retires and the scheduler loop simply scans again.  While the process is RUNNABLE on no hart, the
proof keeps the promise as R4 §4 says: `k_run` stays under the parking hart's thread, its kids
token lent in the `ParkCap` record, and the dispatcher `Obl.move`s it (R4-D6).  `TimerLive` rests
on hart 0 (only hart 0 takes `tickslock`, increments `ticks` and calls `wakeup`, `KI:7206`).

**Assembled**: `xv6SpecGeneric := Safety-without-union ∧ₜ BootLive ∧ₜ SecondariesLive ∧ₜ
ConsoleLive ∧ₜ SchedLive ∧ₜ IntrLive ∧ₜ LockLive ∧ₜ TimerLive ∧ₜ SyscallLive` at the generic
application; `xv6SpecUnion := xv6SpecGeneric ∧ₜ □ₜ unionPhiSync ∧ₜ ShellLive` at the union
application.  The reactive corollary, a consequence of `xv6SpecUnion` as stated:
`□ₜ ¬tainted → □ₜ ¬panicked → □ₜ ¬outOfMemory → ◇ₜ □ₜ powerOn → □ₜ (∀ₜ k, lineTyped k →ₜ ◇ₜ answered k)`;
the two middle hypotheses fall away for the union lines once S-D's arm-by-arm refutation (R3-D3)
and the out-of-memory decision (open question 5) land.  Recovery of today's theorems: read
`Safety` at position `n` of the fair behaviour that extends the finite run (R2's generic
`Live.fair_exists`/`fair_extend`, instantiated for the xv6 image in S-A from the closed adequacy
theorem); `L9` (disk completion) is an instance of `SyscallLive`'s disk rows, not a conjunct.

---

## 5. The kernel as it is: facts that matter (read off the disassembly and the contracts)

- **This fork differs from upstream xv6-riscv**: `printk` writes to UART1 (`prputc` loads `a0 = 1`,
  `KI:816`; `consputc` loads 0, `KI:502`); there is no `panicked` flag and no `pr.locking` (`panic` is
  `printk; printk; j .`, `KI:1473`); 47 `unreachable` sites (all proven dead) and 14 `panic` sites;
  `uartwrite` sends one byte per `LSR.TX_IDLE` check with no ring buffer; `sleep` is split into
  `sleep_prepare`/`sleep`; the scheduler scans with interrupts off except one boundary per pass and
  executes `wfi` with `SIE = 0` (`KI:5873`, `KI:5883`); `release` is `fence rw,w; sw zero`.
- **Test-and-set spinlocks are not starvation-free in the model**, with counterexamples that need
  only the verified programs and the tick: a running process's own `acquire(&p->lock)` in
  `sleep_prepare` can lose forever to the idle harts' scheduler scans (every idle hart re-scans all
  64 slots after each timer interrupt; this breaks `write`/`read`/`wait`); `sys_pause`'s
  `acquire(&tickslock)` can lose forever to hart 0's `clockintr`.  Under the model's reservation
  windows even lock-freedom fails (the holder's `sw zero` can be blocked forever by one spinner),
  which R2's H1 repairs; starvation-freedom still needs a fair lock.
- **Live panic arms (14 sites)**: safety discharges a reached `panic` for free, so `bget: no buffers`,
  `iget: no inodes`, `ilock: no type`, short reads in `dirlookup`/`dirlink`, the `fileread`/
  `filewrite` else arms, three in `sys_unlink`, `fsinit`'s magic test, `forkret`'s boot `exec`,
  `kexec`'s `loadseg` and `kexit`'s `init exiting` are not refuted; `bget` and `iget` are reachable
  by plain user code (resource exhaustion); a panicking hart keeps `bcache.lock` with interrupts
  off, or leaves a log transaction open, stalling every other hart's file-system calls.
- **Unfair broadcast waits**: sleeplocks, `begin_op`, `sys_sync`'s quiescence wait, the disk's
  free-descriptor wait, the pipe waits and `uartwrite`'s per-byte race are wake-all-and-recheck; a
  competitor that recurs forever wins every round.  In the verified union lines the contention is
  finite (at most 3 concurrent log operations, 2 disk requests in flight, one reader and one writer
  per pipe), so a proof-side budget argument works for `ShellLive`; for arbitrary user code the
  antecedents of §4 are the honest statement.
- **Out of memory** is admitted anywhere by `kalloc`'s contract; closing it needs global page
  accounting (which exists only on the `lean-quota` line).
- **Lock order**: deadlock freedom has never been proven; the order read off the contracts is
  acyclic: `wait_lock > p->lock` (`kwait`, `kexit`), `p->lock > kmem/pid` (`allocproc`/`freeproc`),
  every condition lock `> p->lock` (`tickslock`, `cons.lock`, the pipe lock, `vdisk_lock`,
  `log.lock`, the sleeplocks' `lk`) because `sleep_prepare` takes *and releases* `p->lock`
  (`SpecSleepPrepare.lean`: `acquire(&p->lock); p->chan = chan; release(&p->lock)`) so nothing is
  held under it when the condition lock is taken; `pr.lock > uart1.tx_lock`; `cons.lock >
  uart0.tx_lock`; `tx_lock`, `kmem`, `pid`, `bcache`, `itable`, `ftable` hold nothing beneath —
  `uartintr` calls `wakeup` holding no lock (`KI:1820–1890`: no `jal acquire`), `end_op` commits
  after releasing `log.lock`, `bget` releases `bcache.lock` before `acquiresleep`.  Lantana needs
  the order as layers on `acquire`'s counted twin, a table by lock name over the held-lock list the
  contracts already track.
- **Receive livelock**: continuous console input captures a hart in `uartintr`'s drain loop (SEI
  outranks STI), so the hart never takes its timer either (§3 `inputQuiet`).
- **No IPI on wakeup**: a woken process is dispatched when some hart's scan reaches it; idle harts
  leave `wfi` on their own timer or on an external interrupt routed to them (the model's wake test
  reads the PLIC pins since the bump), or on the driver's forced exit, which no proof relies on.
- **The kernel table's A/D race is real** (the C3 lane, 2026-10-22): kernel leaves are mapped with
  `A = D = 0` and the bits are set by hardware on every hart, so two harts first touching one kernel
  page make one of them fail the model's step-7 compare and walk again with its reservation standing
  (`MachCSL/WpPtWalkKpt.lean`); when the re-walk finds the bits set, the reservation dangles until the
  hart's next store or exclusive read (R2 §2) — until the `Lang` drop (decided 2026-10-24), after
  which it dies at the instruction's boundary.  The A/D preset would make the whole path dead.

---

## 6. Kernel changes

| change | status | why | C sketch and consequences |
|---|---|---|---|
| **Ticket spinlock** | **required** for every target past the boot banner | §5: TAS is not starvation-free; every kernel spin must be a plain-load poll, AMO and LR polls being forbidden by the model's reservation windows (R2 §4.2, corollary) | `struct spinlock { uint next; uint now; char *name; struct cpu *cpu; }` stays 24 bytes (`now` in the padding; `name`/`cpu` offsets unchanged, so no embedding struct moves). `acquire`: `push_off(); if (holding(lk)) unreachable(); my = __atomic_fetch_add(&lk->next, 1, __ATOMIC_ACQUIRE)` (→ `amoadd.w.aq`, never an `lr/sc` CAS); `while (__atomic_load_n(&lk->now, __ATOMIC_ACQUIRE) != my) ;` (→ `lw; fence r,rw; bne`, a plain-load spin); `lk->cpu = mycpu();`. `release`: `if (!holding(lk)) unreachable(); lk->cpu = 0; __atomic_store_n(&lk->now, lk->now + 1, __ATOMIC_RELEASE)` (→ `fence rw,w; sw`); `pop_off();`. `holding`: `lk->cpu == mycpu()` (sound: only the holder writes the owner word, `mycpu()` after winning and 0 before releasing; the existing `wp_s_ld_lkcpu_notheld` argument, `MachCSL/WpLock.lean:573/818`; the `swtch` hand-over keeps the hart as holder on both sides). The psABI mapping is assumed, not compiled (open question 3). Judgment, pending S-B: about 160 of 193 text symbols shift; 554 bytes of slack before the page-aligned trampoline keep data, rodata, user images and `fs.img` in place. Verification: a new `amoaddAq` access type with read and write leaves (S-mode has only `amoswap.w.aq` with a constant write value today, `execSpecF_amoswap_w_aq`, `MachCSL/WpSmodeAtomic.lean:269`; under interface v2 an AMO is the footprint announcement, the exclusive read with the `Atomic` access kind carrying `aq`/`rl`, register events and the conditional write — no barrier event, `execute_AMO`, `InstsEnd.lean:19864`; judgment 300–600 lines); the lock invariant over two word histories plus a ticket map, with (a) 32-bit tickets: the invariant is over the interval `[now, next)` mod 2³² with `next − now ≤ NCPU` (Lantana's `TicketLock` uses naturals), (b) `release`'s `lk->now + 1` is a *plain* load the holder must show reads the latest `now` store — through the acquire fence after the winning read (`fencePost`, `MachCSL/TsoMem.lean:357`) for a hart that spun, and by own-store visibility otherwise — and (c) the draw's exclusive read stamps the lock words' coherence floors at the top (`HRead.afterExcl`, `MachCSL/TsoMem.lean:284`, since decision (19)) and, being `.aq`, lifts the view floor to `top` (`MState.afterExcl`, `MachCSL/Lang.lean:198`), which is where the `viewLb` receipt comes from and why the spin's later plain loads of `now` never read older than the draw; `lockWords` gaining the bytes at +4; the lock layer (`MachCSL/Lock.lean`, `WpLock*.lean`, `Xv6/Proof{Acquire,Release,Holding,Initlock}.lean`) re-proved as safety. The `isLock`/`ACQUIRE*`/`wp_acquire` interface is unchanged (241 `isLock` files, 94 files mentioning `ACQUIRE*`, 47 `wp_acquire*` files); `initlock`'s raw-word contract (`Xv6/SpecInitlock.lean`) and `lockWords` (28 files) are not. The Lantana proof is `TicketLock.acquire_spec`'s pattern: the spin waits ≤ 7 tickets ahead (one per other hart) by witness induction on the holder's unlock promise; the draw waits ≤ 7 windows by H1 (R2 §4.2); per-call-site critical-section measures; the view floor (R2 §4.1) for the spin; lock layers by name. |
| **A/D preset** in `mappages` (`PTE_A | PTE_D`) | **optional** since 2026-10-24 (specified R2 §4.4; R2-D3 decided the `Lang` drop instead, which makes every dangling reservation die at its instruction's boundary; the owner's decision (19) of 2026-10-22 had deferred the preset "until it is needed", and it is no longer needed for feasibility) | with the drop alone R2's bound is `7 + X` with `X` *static* (one exclusive re-read per hart per kernel PTE per era); with the preset `update_PTE_Bits` answers `none` on every kernel leaf, no walk re-reads a leaf PTE exclusively, the retry rules of `WpPtWalkKpt` become unreachable arms, `X = 0`, the bound is exactly ≤ 7, and `KptInv` may collapse to exact values — a proof-engineering gain, decided with R3-D2's bundle | one immediate (judgment: `mappages` does `ori a5,a5,1; sd a5,0(a0)`, `KI:3076–3130`; with `PTE_A|PTE_D` it is `ori a5,a5,0xc1`, same width, so `mappages` is not reshaped); page-table proof constants +`0xC0`; same bump |
| FIFO sleeplock (`now` in the 48-byte struct's padding) | optional | removes one of five unfair waits; the finite-contention budget covers `ShellLive` anyway | cheap C, ~0.3 bump-equivalents of proof (judgment); only if decided before the bump |
| `piperead` test `n > 0` before waiting | optional defect fix | `read(fd, buf, 0)` blocks (`claude-notes/kernel-defects.md:289–296`) | one line; reshapes `piperead`; same bump only |
| panics → error returns in `iget`/`bget` | **not recommended** | large C and proof changes; the `panicked` escape and arm-by-arm refutation are cheaper and honest | — |
| an IPI on `wakeup`; a bounded `uartintr` drain; writer preference in `begin_op`/`sys_sync`; a `panicked` flag | **not recommended** | each is moderate C plus proof for a property that antecedents or oracles already state honestly; a bounded drain in particular does not help, because SEI stays pending at every trap return and outranks STI | — |

Alternatives rejected for the lock: a bounded-bypass arbitration assumption in the memory model
(the model cannot tell a failed acquire from any other AMO reading 1, and it would be false of some
hardware); a trace-level lock hypothesis (`lWP` proofs cannot consume trace antecedents).

---

## 7. The kernel-bump pipeline

The pipeline is mature (`notes/design/kernel-rebase-pipeline.md`, `claude-notes/xv6-bump-playbook.md`)
but cannot run in this container: the image is rebuilt only where the pinned `riscv64-linux-gnu-gcc`
15.2 reproduces the ELF md5.  Precedents: the quota bump (257 files) and the pid bump (252 files)
each landed within about an hour of their rulings.  Steps: (1) commit on the chosen kernel line;
(2) build the ELF; (3) `tools/dump_kernel.py`, `tools/dump_elf_image.py`, `tools/gen_kernel_data.py`,
`make check-gen-kernel KERNEL=…` (`tools/ci/reports.mk:31–48`); (4) `tools/rebase_kernel.py`
literal, then `--fixup` once, then `--symbolic`, with one `--intervals` file for the reshaped
`holding`/`acquire`/`release` (and `initlock` or `piperead` if reshaped; `mappages` is not expected
to be); (5) fix the bridge lemmas; (6) the stack-budget cascade if `acquire`'s frame grows past its
4 slots; (7) re-prove the reshaped functions and the lock layer; (8) `make check-gen`, audit,
`tools/ci/tcb.sh` — the module/axiom/`opaque` sets per theorem unchanged, and, since the content pin
of 2026-10-23 (policy §6), `tcb.sh --update` in the bump commit: every `Xv6/KernelImage.lean`
constant is a trusted definition in the cones, so the kernel image's hashes move by construction,
and so do the lock layer's statement-level definitions if restated (`lockWords`, `isLock`'s
family); the `expected.json` diff is read line by line and must be confined to those, then
`tcb.sh && tcb.sh --self-test` — coverage (no new functions), `envfacts`, `tools/ci/run_all.sh`; (9) README, STATUS, the dump headers, the attribution clone at
`run_all.sh:201`.  A kernel-only change touches neither the user images, `fs.img`, `tools/sh_rebase`
nor the conformance captures, provided the commit touches neither xv6's `Makefile` nor `user/`
(playbook §4g).  Estimate (judgment): 1–1.5 bump-equivalents for the ticket lock (relayout
0.4–0.5, the lock layer 0.5–1), +0.3 for a FIFO sleeplock, +0.05 per later upstream bump.

---

## 8. Plan

| phase | work | acceptance | depends on |
|---|---|---|---|
| S-A statements | `Xv6/Live/Spec.lean`: every atom and component of §4 as compiled `TrProp` definitions over the wrapper (`inputQuiet`, `panicked`, `outOfMemory`, `allStarted`, `holds`/`spinning`, …); `Xv6/Live/Targets.lean`: the theorem statements as `def`s of their `Prop` (no proofs); `Xv6/Live/Run.lean`: R2's generic `fair_exists`/`fair_extend` instantiated from `Xv6/LinkSystemAdequacyClosed.lean`; `lmDisc_prefix`; the corrected table and the escape set as docstrings | `lake build Xv6.Live --wfail`; no `sorry`; `lmDisc_prefix` proved; `tools/check_layering.sh` admits `Xv6/Live`; `tools/ci/tcb.sh` unchanged (S-A states `def`s of `Prop`s, so nothing enters the content pin until a theorem is registered); the owner reads and approves the statements | R2 B1 (`MachCSL/Live/Atoms.lean`) |
| S-B probe | outside the container: build `b72cbac1` + the ticket-lock patch (+ A/D preset, + any bundled change) with gcc 15.2; re-dump; `tools/rebase_kernel.py` dry run; record the moved and reshaped sets, `acquire`'s frame size, the `amoadd`/`addiw` encoding, the spin's register, whether anything outside `spinlock.c`/`vm.c` reshapes | the report of the dry run | R3-D1, R3-D2, a host with gcc 15.2 |
| S-C bump | the pipeline of §7 as one commit; the lock layer re-proved as safety; `amoaddAq` leaves; `lockWords` and the boot carve | all CI steps green; `tcb.sh` module and axiom/`opaque` sets unchanged and its content diff confined to the kernel image and the lock layer, read and recorded (§7 step 8); the audit set unchanged; coverage unchanged | S-B, R2-D3 (and R2 B2 if the `Lang` drop lands with it) |
| S-D spec-side work | the classification of the 14 `panic` sites; the `outOfMemory` form (R3-D3 sub-decision); the RUNNABLE-leaves-only-to-RUNNING invariant as a lemma; `lockLayer` by name with the acyclicity check extracted mechanically from the `ACQUIRE` sites; the antecedents of the syscall table as definitions; three disassembly checks handed over by R2: does any store clear PTE bits 6–7 (R2 §9 Q4), does `plicinithart` enable every wired source on every hart (whether `IntrLive` keeps `inputQuiet`), and the DMA-footprint invariant (no AMO or PTE page inside a `bcache` buffer or the virtio ring; R2 §4.7, hypothesis of R2 B5's device lemma); after S-C, whether the kernel-table retry rules of `WpPtWalkKpt` are kept as unreachable arms or simplified with `KptInv` (R2 §9 Q8) | a table of the 14 arms with status ∈ {refutable now, needs a resource bound, application}; the atoms and the invariant compiled; the three checks answered with `KI:` citations | S-A |
| S-E the lock's liveness | `LockLive` via the Lantana ticket pattern over the new lock layer; the two ≤ 7 bounds of §6 | the first lock-contended theorem | S-C, R2 B5, R4 I3 |
| S-F application budgets | `ShellLive`'s finite-contention budget through the fs contracts and the user tier (card 5: judgment several thousand lines); the counted user-mode engine the generic `SchedLive` needs under arbitrary user busy loops (card 10); the targets then follow README's L-order | L8 proved for the union lines; the generic theorem's user-mode allowance (R4 open question 2) settled | S-D, S-E, R4 I3 |

---

## 9. Decisions

| id | decision | recommendation |
|---|---|---|
| R3-D1 | the kernel line and the builder: a branch on `verified` (this line), on `verified-quota` (`lean-quota`), or upstream `mit-pdos/xv6-riscv`; who builds the image | upstream if possible (everyone gets fair locks, no third kernel line); the host builds |
| R3-D2 | what the one bump carries: the ticket lock (required); the A/D preset, the FIFO sleeplock and the `read(fd, 0)` fix (optional; the preset became optional on 2026-10-24 with the `Lang` drop, R2 §4.4) | the ticket lock; take the preset with it (judgment: cheapest moment, exact ≤ 7, `KptInv` collapse); decide the other two with `ShellLive`'s schedule |
| R3-D3 | the escape set and the antecedents in the top-level statements: `panicked` (entry form), `outOfMemory` (state atom on `kmem.freelist`, or a wrapper ghost in the cone), `inputQuiet`, finite competitors | accept; the state-atom form of `outOfMemory`; refute panic arms for the boot and the union lines arm by arm |
| R3-D4 | one theorem or two (generic and union) | two, as today |
| R3-D5 | `SyscallLive`'s incarnation vocabulary: `satp` within an era, or the NI ledger's `(era, pid)` | `satp` for readability (a successful `exec` then reads as `gone` of the old root); restate over the ledger if it is in the statement anyway |
| R3-D6 | state the strong scheduler fairness (RUNNABLE infinitely often ⇒ RUNNING infinitely often) explicitly | derive it: `always_eventually_resp` (`Lantana/Trace/TracePropRules.lean:282`) on `SchedLive` without the "ceases to be runnable" disjunct, which the RUNNABLE-leaves-only-to-RUNNING invariant (S-D) justifies |
| R3-D7 | the first statements without cuts (`NoCut`), cut-tolerant forms later | yes |

What the owner accepts with R3-D3 and R3-D4 (consequences worth seeing): under the generic theorem
one user process can discharge *every* promise through `panicked` (`kill(1)` → `kexit`'s `init
exiting`; 50 `open`s across four processes → `iget`), which is honest but means the generic
theorem's content is in its union instance and in S-D's refutations; `exec` of an unverified
program is the `tainted` escape (card 10); the union statement's cone contains `ulmG`, `lmDisc`
and the line model, as today's `unionAdequacyClosed` already does.  `SecondariesLive` (L3) is a
conjunct; L9 (disk completion) is an instance of `SyscallLive`, not a conjunct.

---

## 10. Open questions

1. Which of the 14 `panic` sites can the current contracts refute without new invariants (S-D)?
2. Does the ticket `acquire` keep its 4-slot frame (no stack cascade), and does GCC keep `my` in a
   caller-saved register?  Only the S-B build answers.
3. ~~Does Sail's AMO with `.aq` emit a barrier event the S-mode leaves must cover~~ — no: under
   interface v2 the AMO's events are the announcement, the exclusive read (the `Atomic` kind carries
   `aq`/`rl`) and the conditional write (`execute_AMO`, `InstsEnd.lean:19864`); the open part is GCC
   15.2: does it emit `amoadd.w.aq` / `lw; fence r,rw` / `fence rw,w; sw` as the psABI table says and
   a single `fence rw,w` for the release (the dump says yes for today's image)?
4. The pipe `read(fd, buf, 0)` defect: fix in the bump, or keep masking it with the antecedent?
5. Out of memory: port `lean-quota`'s credit accounting, a bespoke bound for the union lines, or
   keep the escape?
6. Does `plicinithart` enable every wired source (1, 10, 12) on every hart's S context?  If so
   `IntrLive` can drop `inputQuiet` (S-D).
7. The dispatch promise when the *parking* hart is captured: `k_run` is under that hart's thread
   (R4-D6) and its fuel is paid from that hart's tick oracle, which a captured hart never consumes;
   the dispatcher's `Obl.move` must then be the discharge path.  To settle with R4 open question 2
   before `SchedLive` for the generic theorem.
8. `ConsoleLive` across a cut: `accLen` reads the device, which `PowerOn` resets; whether
   `devs.wire` persists across eras decides whether the `off` disjunct suffices or an era-relative
   form is needed.
