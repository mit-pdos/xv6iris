# M3a: the first UART's root under its standing promise

The root keeps its standing promise for ever, and the hypothesis of M3a2 holds on the device
side: with the dead case in the step's accessor (`wpDevAt_localD`, a variant built on
`lwp_dev_step`), the root's loop closes (`root_loop`), and no statement of an existing file
changed.  The invariant's side of the primary's three stores is a lemma (`uart_store_au`) in the
accessor form the hart's rule with the dead case will take; that rule is task M3h's, so the
stores' half of the hypothesis is checked only up to that accessor.  The waiting primary gets
three lemmas on the invariant, and the boot gets its part for the UART.

Written 2026-12-02 by the prover of tasks M3a and M3a2 (Claude, Opus 5.5), on branch
`agent/sub-agent-af408310275e66f88`.  It merges `agent/mach-toy-next` twice (at `25fb00236`,
the ledger's merge, and at `84af72e2a`, M2d); `relink.sh` gives `287 linked, 8 replaced,
18 new`.  `cd toy && LEAN_NUM_THREADS=4 lake build MachToy +MachCSL.WpDevDead` is green, 639
jobs, with `Slots`, `Boot` and `Safe`.  The new code is `toy/MachCSL/WpDevDead.lean` (317 lines)
and `toy/MachToy/UartRoot.lean` (1754 lines), imported by `toy/MachToy.lean`.  No `sorry`,
`admit`, `axiom` or `native_decide`; no raised limit; `#print axioms` of every theorem below
gives `propext`, `Classical.choice`, `Quot.sound`.  The hart side of item 2 (the store with the
dead case down to the rule at a bill) was moved to task M3h before I started it; none of it is
written here.

## The device rule, whose accessor may answer that the era is over

The accessor of a local device's step is handed the machine's half of the history and answers
`genDead genId` or the device's half of its mirror; the rule refutes the first with the
generation's authority, which `lwp_dev_step` lends it through the power interpretation.  A
*local head* is the root's restart at `pure ()`, a choice, or a guarded update of the device's
state (`LocalHead`); `LocalStep` is the step it takes, `DevMoves` what the moves say (at a
choice of the root, `Fairness.ChooseMoves` at the answer taken; anywhere else nothing is
granted), and `ObsFacts` the history's facts.

```lean
theorem wpDevAt_localD (i : ThreadId) (c : Fairness.Idx → Nat) (B : OblIds) (d : DevId)
    [hd : DevDiskInert d] (tid : TaskId) (m : DevProg d) (hm : LocalHead tid m) :
    (∀ h : List Obs, obsAuth h ={⊤,∅}=∗
      genDead (genId (GF := GF)) ∨
      ∃ s : DevSt d, devFrag d s ∗
        ∀ (os : List DevObs) (m' : DevProg d) (s' : DevSt d),
          ⌜LocalStep d tid m s os m' s' ∧ ObsFacts (genId (GF := GF)) h d s⌝ ={∅}=∗
          (⌜DevBelow m' m⌝ ∨ Obl.fuels B ℵ) ∗ ∃ (R : OblIds) (Rf : FairWitIds),
            Wit.layers R ∗ Fair.witnesses Rf ∗
            ∀ mv, ⌜DevMoves i d tid m m' mv⌝ -∗ Wit.creds R -∗ Fair.outcomes mv Rf -∗
              Fair.countsOn (thOwns i) (fun f => c f + (mv f).grants) -∗
              ▷ (£ 1 -∗ devFrag d s' ={∅,⊤}=∗ obsAuth (h ++ os.map Obs.dev) ∗
                Fair.countsOn (thOwns i) (fun f => c f + (mv f).grants) ∗
                wpDevAt i (fun f => c f + (mv f).grants) B d tid m'))
    ⊢@{IProp GF} wpDevAt i c B d tid m
```

Two companions unfold `wpDevAt` as `wpDevAt_bill` does: `wpDevAt_mupdD`, a model update in front
of the next step that may change the bill (it is `wpDevAt_bill`), and `wpDevAt_wit_allocD`, a
fairness witness of an assumption `f` with `thOwns i f`, allocated at its count.

The rule is the one use of `lwp_dev_step` in the new code.  Its proof is 163 lines; about 120 of
them are `wpDevAt_lift_gen`'s proof as it stood (the era bookkeeping, the history's close, the
passed generation's self-loop).  The new lines refute the dead answer (3), turn a machine step of
a local head into a `LocalStep` (`localStep_of_devStep`, 25), and build `DevMoves` from
`chooseMoves_move` and `ungranted_dev` (15).

**The fold.**  When `wpDevAt_lift_gen`'s callback may itself answer `genDead genId`, its live
branch refutes the answer with `genAuth_dead`, as this rule does; it already destructures the
generation's authority.  `wpDevAt_localD` then becomes a wrapper of the base lemma: the
`LocalStep` and `DevMoves` facts are drawn from the base lemma's step and moves, with no second
copy of the era bookkeeping.  In the main tree the same change reaches the device's lifting
lemmas of `MachCSL/WpDev.lean` (`wpDev_lift_obs_disk`, `wpDev_lift_obs`, `wpDev_lift`), whose
callbacks would gain the same disjunct; no client that never opens a registry in a step changes,
since the alternative is a disjunct it never takes.

**The merge of the ledger's change** reached this file in the counts only: `Fair.countsOn
(fun f => f.owner = i)` became `Fair.countsOn (thOwns i)` in the statement, the empty entry of
the passed generation is `ledgerEntry_dev_empty`, and `wpDevAt_wit_allocD` takes `thOwns i f`.

## The hart side and the primary's stores

The store's rule with the dead case is task M3h's.  The invariant's side of the store is
`uart_store_au`, in `devWriteAU`'s form with the alternative "the era is over".  It opens the
UART's invariant and then the registry; on a dead registry it closes both and answers
`genDead g`; otherwise it takes the link's quarter with `toyLink_store`, which needs the
primary's promise `sends n` registered, and after the store moves both halves of the counter to
`n + 1`.

```lean
theorem uart_store_au (g : Nat) (n : Nat) (ks : OblId) (p : Lantana.Parent) (w : BitVec (8 * 1))
    (bt : BitVec 8) (hk : toyBytes[n]? = some bt) (hb : BitVec.extractLsb' 0 8 w = bt) :
    uartLinkInv γ γp γs γl γb E j ∗ registry (eraSpec g) E.regNames ∗ genCertAt0 g E ∗
      MonoNat.auth_own γ (.own ½) (MaxNat.ofNat n) ∗ (⌜n + 1 < 3⌝ ∨ sectorDone) ∗
      CrashRegistry.own E.regNames ks (Tag.sends n) p ⊢
    |={⊤,∅}=> (genDead g ∨ ∃ u : UartState, devFragAt E (.uart .uart0) u ∗
      ⌜((devSig (.uart .uart0)).write u 0 1 w).isSome⌝ ∗
      ▷ (∀ u', ⌜(devSig (.uart .uart0)).write u 0 1 w = some u'⌝ -∗
        devFragAt E (.uart .uart0) u' ={∅,⊤}=∗
        MonoNat.auth_own γ (.own ½) (MaxNat.ofNat (n + 1)) ∗
        CrashRegistry.own E.regNames ks (Tag.sends n) p))
```

At the toy's instance `devFragAt E` is `devFrag` and `genDead g` is `genDead genId`, so this is
M3h's accessor with `Ψ` the counter's half and the record.  The primary makes `sends n` in a
model update in front of the store (M2d's `promise_new_under`), so the queue's new byte is
covered when the store runs.

Which other steps of the toy need a read or a word store with the dead case: none of the
primary's reads.  Its poll of the disk's used index reads through the disk's invariant, which is
in no link, and it never reads the UART.  Its other device stores (the disk's registers) touch no
link either.

Whether a hart-side variant makes a registry open in a step usable for the FlagLive prover: yes
for an accessor of the M3h form, which may answer dead and so may open the registry inside the
step.  The flag's store is a RAM store, not `devWriteAU`, so it would need the same alternative
in the RAM store's accessor (another variant).  Where nothing has to come out of the registry
during the step, M2d's model update in front of the step (`WpAtPromise.lean`) is enough and
needs no variant.

## The UART's invariant for the link

The invariant holds a quarter of the mirror at the state `u`, beside `linkR`:

```lean
def linkR (γ γp γs γl γb : GName) (γr : CrashRegistry.Names) (j : ThreadId) (u : UartState) :=
  iprop(∃ (n : Nat) (k : OblId) (b : Nat) (f : Bool) (L : List (OblId × Nat)),
    MonoNat.auth_own γ (.own ½) (MaxNat.ofNat n) ∗ ⌜UartPinned n u⌝ ∗
    (⌜n < 3⌝ ∨ sectorDone) ∗ popsCur γp k b f ∗
    ⌜b ≤ u.wire.length ∧ (f = true → u.tx ≠ [] ∨ b < u.wire.length)⌝ ∗
    Wit.layer k 0 ∗ sentAuth γs u.wire.length ∗
    CrashRegistry.own γr k (Tag.pops b) (.thread j) ∗ boundAuth γb b ∗
    MonoList.auth_own γl (.own 1) L ∗ ⌜SeenOk L k b u⌝)

def uartLinkInv (γ γp γs γl γb : GName) (E : EraGS) (j : ThreadId) :=
  inv (uartN .uart0) iprop(∃ u, devShareAt E (.uart .uart0) ¼ u ∗ linkR γ γp γs γl γb E.regNames j u)
```

`n` is the primary's count of bytes stored (the other half is the primary's).  `(k, b, f)` is the
root's current promise `pops b`, half with the root; `f` says the root has seen the queue not
empty at a front since the promise was made.  `sentAuth` counts the bytes sent; its lower bound
`sentLb` is persistent.  The promise's registry record `own` is the invariant's, not the root's,
so that a waiter can tell the current promise is not discharged.  `boundAuth` is a counter at the
current bound, which only grows.  `L` lists the promises a waiter has seen, and `SeenOk L k b u`
says each is the current one, seen while the queue was not empty or more than `b` bytes were
sent, or has a bound below the current bound.  This replaces the stamp of my first report: a
waiter records the promise it sees, and a renewal from a seen promise is always a send.

## The root's theorem

The root's loop is stated at its restart, at every counts `c` and every current promise:

```lean
def rootPay (γs) (j) (c : Fairness.Idx → Nat) (k : OblId) (b : Nat) :=
  iprop((∃ kw α e, ⌜c (.arm j 0) = e⌝ ∗ Fair.wit kw (.arm j 0) e ∗ Fair.fuels kw α (rootPkg k) ∗
      (Obl.fuel k 0 ℵ ∨ Fair.cred kw 1)) ∨
    (∃ n, sentLb γs n ∗ ⌜b < n⌝))

def rootIH (γp γs) (E) (g) (j) :=
  iprop(∀ c k b f, rootRec E.regNames g j k b -∗ popsCur γp k b f -∗ sentLb γs b -∗
    rootPay γs j c k b -∗ @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask (.pure ()))

theorem root_loop (heq : MachFixedGS.obsPred = toyObsPred) :
    rootCtx γ γp γs γl γb E g j ⊢ rootIH γp γs E g j

theorem root_start (heq) (c) (k) :
    rootCtx γ γp γs γl γb E g j ∗ rootRec E.regNames g j k 0 ∗ popsCur γp k 0 false ∗
      sentLb γs 0 ∗ Obl.fuel k 0 (ℵ + ℵ * ▽) ⊢
    @wpDevAt GF (toyI E g j) j c {k} (.uart .uart0) rootTask (.pure ())
```

`rootCtx` is the invariant, the era's registry, its certificate and the trace invariant;
`rootRec` the root's records of `pops b` (its thread's and the promise's children, the
promise's persistent part); `rootPkg k` the package `{k ↦ (0, ℵ)}`; `toyI E g j` the era's
instance at the root's thread with the toy's group.  `rootPay` is what pays the next restart: a
witness of the transmit arm at its count with its package and either a large unit or a credit,
or more than `b` bytes sent, which makes the front renew.

The proof is a Löb induction at the restart, closed on the first attempt.  The front
(`root_front`, a model update) renews the promise when more than `b` bytes are sent or the queue
is empty, and otherwise keeps it and sets `f`.  The restart is paid by the unit or a credit, or by
the new promise's reserve.  At the body's choice the transmit arm is granted (`arm j 0` resets)
or refused, which gives the witness a credit.  At the transmit arm's front a kept promise has
`f`, so the queue is not empty or more than `b` are sent, and the step leaves more than `b` sent;
a renewed one keeps a unit and fills a fresh witness's package.  The receive arm's byte choice
leaves the count of `arm j 0` alone.  Each step goes through `root_step`, the one use of
`wpDevAt_localD`, which opens the invariant, the registry and the trace invariant, joins the two
quarters, and keeps the link (`toyLink_move`), the trace predicate and the invariant's facts.

One statement of my own changed on the way: `root_front`'s dead case gives the bill back, which
the weakest precondition after the model update needs.

## The fuel

A `pops` promise is made with `ℵ + ℵ · ▽`.  One `ℵ` pays a restart, in the round where the
promise is made at the restart's front, or in the next round where it is made at the transmit
arm's front.  The rest fills the package of a witness of `arm j 0` allocated then, one `ℵ` per
credit.  A refused transmit arm gives a credit, which pays the next restart.  A granted arm makes
the witness stale, and every grant is followed by a renewal (a send at the next restart's front,
an empty queue at the arm's front), which brings a new witness.  Every other step lands below and
the ledger pays it.

## What the waiting primary gets

Three lemmas on the invariant, for a primary that has stored byte `jb` and waits for it to be
sent; a fourth gives the guarantee its discharge of `sends jb` needs.

```lean
theorem uart_peek (n jb x : Nat) (hj : jb < n) :
    uartLinkInv γ γp γs γl γb E j ∗ MonoNat.auth_own γ (.own ½) (MaxNat.ofNat n) ∗ boundLb γb x ⊢
    |={⊤}=> MonoNat.auth_own γ (.own ½) (MaxNat.ofNat n) ∗
      ((∃ w, ⌜jb < w⌝ ∗ sentLb γs w) ∨
        ∃ i k b, ⌜x ≤ b ∧ b ≤ jb⌝ ∗ Wit.layer k 0 ∗ popsSeen γl i k b)

theorem uart_seen_discharged (g i : Nat) (k : OblId) (b : Nat) :
    uartLinkInv γ γp γs γl γb E j ∗ registry (eraSpec g) E.regNames ∗ popsSeen γl i k b ∗
      Obl.discharged k ⊢ |={⊤}=> (genDead g ∨ ∃ b', ⌜b < b'⌝ ∗ boundLb γb b')

theorem uart_share_acc (w : Nat) :
    uartLinkInv γ γp γs γl γb E j ∗ sentLb γs w ⊢
    |={⊤, ⊤ \ ↑(uartN .uart0)}=> ∃ u, ⌜w ≤ u.wire.length⌝ ∗ devShareAt E (.uart .uart0) ¼ u ∗
      (devShareAt E (.uart .uart0) ¼ u ={⊤ \ ↑(uartN .uart0), ⊤}=∗ True)

theorem guar_sendsR (g jb : Nat) (u : UartState) :
    ⊢ guar iprop(devShareAt E (.uart .uart0) ¼ u ∗ genCertAt0 g E ∗ ⌜jb < u.wire.length⌝)
      ((eraSpec g).goal (Tag.sends jb))
```

At a step, the primary peeks: either byte `jb` is known sent, and it discharges `sends jb` with
the lent quarter (`uart_share_acc`, `guar_sendsR`, `toyLink_delete_sends`), or it names the
current promise `k` as a witness at layer 0.  When `Wit.creds` hands back `k`'s discharge in
place of a credit, `uart_seen_discharged` says the current bound has passed `b`.  The next peek,
given that bound, sees a promise with a larger bound or byte `jb` sent.  So the primary's fuel
for the wait needs one extra lap per discharge, at most `jb + 1` of them, beside the credits of
the promises it names.

## The boot's part

```lean
theorem uart_boot (g : Nat) {tags} {Em} :
    devFragAt E (.uart .uart0) Uart.reset ∗ CrashRegistry.opened (eraSpec g) E.regNames tags ∗
      CrashRegistry.kids E.regNames (.thread j) ∅ ∗ billIs j ∅ ⊢
    |={Em}=>m ∃ γ₀ γp₀ γs₀ γl₀ γb₀ k, ⌜get? tags k = none⌝ ∗ uartLinkInv γ₀ γp₀ γs₀ γl₀ γb₀ E j ∗
      devShareAt E (.uart .uart0) ¼ Uart.reset ∗ MonoNat.auth_own γ₀ (.own ½) (MaxNat.ofNat 0) ∗
      CrashRegistry.opened (eraSpec g) E.regNames (insert tags k (Tag.pops 0)) ∗ billIs j {k} ∗
      rootRec E.regNames g j k 0 ∗ popsCur γp₀ k 0 false ∗ sentLb γs₀ 0 ∗
      Obl.fuel k 0 (ℵ + ℵ * ▽)
```

It takes what the power-on hands the boot hook for the root's forked thread (M2d's
`forkedRecs`): its children, none, and half of its bill's record, empty.  The quarter at reset is
the link's UART part, which covers nothing at an empty queue; the counter's half is the
primary's; the records are what `root_start` takes.

## What changed in U3's statements

Nothing.  `uartPinInv`, `uart0_*_au`, `uart0_safe_pinned`, `devices_setup_pinned` and
`primary_safe_pinned` are unchanged, and `Slots`, `Boot` and `Safe` build with them.  The
invariant for the link is a new definition beside the pinned one; the stage that assembles item 5
switches the boot from `devices_setup_pinned` to `uart_boot` and the primary's stores from
`uart0_*_au` to `uart_store_au`.

## What was refuted

Nothing of M3a2's hypothesis.  Two design points of my first report were wrong and are replaced
here: the root cannot hold its promise's registry record if a waiter is to tell that the current
promise is not discharged, so the record is the invariant's; and the stamp is replaced by the
seen list with the bound's counter, which needs no order between the waiter's write and the
root's renewal.

## What xv6's devices would need beyond this

The disk's root has two declared arms, poll and drain, each with its own witness and package.  Its
drain moves the durable image, so its rule must also take the lent durable authority through the
client's write permit, as `wpDev_lift_obs_disk` does; `wpDevAt_localD` asks `DevDiskInert d`.  A
DMA write that a reservation blocks is not a local head; it needs a witness of `dma i tid` and a
large unit per retry.  Any device whose link holds a share of its mirror needs the dead case at
every step that moves its state, hart or device; after the fold that is the base lemmas'
alternative, with no variant.

## The stop at the step, before M3a2 (as written then)

I stopped before building item 3, because the hypothesis fails at the first step that must
touch the link.  The link of task G2 holds a quarter of the first UART's mirror.  So every step
that moves the UART's state must take that quarter out of the era's registry while the step is
open, and give it back at the new state.  The client opens the registry inside the base's step
accessor, and there the registry may answer "dead", with `genDead g`.  The client cannot refute
that answer, because no base rule lends it the generation authority, and it cannot proceed
without the quarter.  So no step of the root that moves the UART's state can be proved from
`wpDevAt_lift_gen` as it is stated.  The same holds for the primary's stores, whose accessor
`devWriteAU` has the same shape; my G2 report missed this, and `toyLink_store` is unusable as it
stands.  Two small changes to the base would each remove the obstruction; they are below.  I made
neither, as the brief asks.

Written 2026-12-02 by the prover of task M3a (Claude, Opus 5.5), on branch
`agent/sub-agent-af408310275e66f88`, after merging the lane's branch at `f743a4f86`
(`relink.sh`: 287 linked, 8 replaced, 13 new; build green, 621 jobs).  No code is committed for
this task.

### Where it fails

The base lemma's callback (`wpDevAt_lift_gen`, `toy/MachCSL/WpDev.lean`) is called only for a
live step, at a state `g` with `threadLive g genId`.  It lends the client the machine's
interpretation, the machine's half of the history, the durable disk's authority and the
started-generations authority.  It does not lend the generation authority `genAuth`.  Inside
it, the client opens the era's registry with `CrashRegistry.registry_acc`, which returns
`(∃ tags, opened ∗ link) ∨ genDead g`.  In the dead case the client holds `genDead g`, a lower
bound of the generation counter past `g`.  Only `genAuth` refutes it (`genAuth_dead`), and only
the state interpretation holds `genAuth`.  None of the lent resources ties the generation counter
to anything: `startAuth` counts power-ons, and is the same before and after the cut of era `g`.

In reality a live step never meets a dead registry: the only killer is the power thread, and its
cut makes the era's threads dead at once.  But the proof cannot see that inside the accessor.

Taking the quarter out earlier does not help.  A model update in front of the step has the state
interpretation and can refute the dead case, but it must close the registry again, with the link
whole; the link without its quarter does not guarantee its reading.  The dead case is harmless
only where a resource goes back into the registry, never where one comes out.

The primary's stores meet the same case.  `wp_m_sb_dev` (`toy/MachCSL/WpMmodeDev.lean`) takes the
client's accessor `devWriteAU d off 1 w Ψ` (`MachCSL/SmodeDevDefs.lean`, a linked file), which is
`|={⊤,∅}=> ∃ s, devFrag d s ∗ …`.  To give the half of the mirror the client must join the UART
invariant's quarter with the link's, and the registry may answer dead.

ToyMach does not meet this, because its base rules take the dead case from the caller: its pop
rule's accessor is `|={⊤,∅}=> eraOver g ∨ ▷ …`, and the rule refutes `eraOver g` with the state
interpretation (`wpDevAt_pop_acc_mupd`, `Lantana/ToyMach/RulesAt.lean`).

### The smallest changes

Either of these is enough; the first is smaller.

1. **The step accessors take the dead case.**  `wpDevAt_lift_gen`'s callback may return
   `genDead genId` in place of its first result, which the lemma refutes with the state
   interpretation's `genAuth`, as ToyMach's rules do.  Or the callback is lent
   `genAuth genId` and gives it back; then the client refutes the dead case itself.  For the
   harts, `devWriteAU` and `devReadAU` gain the alternative `genDead genId ∨ …`, and the hart's
   device rules (`wp_m_sb_dev` and its neighbours, `wp_m_sw_dev`) refute it.  `devWriteAU` is in
   a linked file, so this changes the main tree's file or adds a variant of it and of the rules
   in the overlay.
2. **The cut returns the dead group's link to the client.**  The power thread's cut takes the
   registry's content and drops the link (`toy/MachCSL/Power.lean`).  If it handed the link to a
   client hook instead, the UART's invariant could hold "the link has the other quarter, or the
   quarter is back here", and the hook would move the quarter back at the cut.  A client that
   finds the registry dead in a step would then take the quarter from the invariant, with no
   contradiction needed.  This changes the cut's statement and every client's hooks.

Building the root's rule on `lwp_dev_step` instead, which hands its callback the whole power
interpretation, would solve the device side without changing a file, at the cost of repeating
the era bookkeeping of `wpDevAt_lift_gen` in the new rule.  It does not help the primary's
stores, so I did not take it.

### What the rest of the design needs, checked on paper

These points hold with either change; I worked them out before stopping.

**Registry operations run in front of a step, not in its tail.**  The tail of
`wpDevAt_lift_gen` is `▷ (£ 1 ={∅,⊤}=∗ …)`, a fancy update, while `promise_create`,
`promise_discharge_drop`, `bill_obl_new` and `bill_erase_discharged` are model updates.  So the
root renews its promise in a model update in front of its next step (`wpDevAt_bill`, or a
`wpDevAt_mupd` derived from it).  Such an update runs at the thread's next step, with no other
step between them.

**Where the root discharges and renews `pops b`.**

- At the front of its restart (the body at `pure ()`), if more than `b` bytes are sent, it
  discharges and makes `pops w`, where `w` is the wire's length then.  "More than `b` sent" stays
  true until the cut, so a front some steps after the send still sees it.
- At the front of the transmit arm's step, if the queue is empty, it discharges and makes `pops`
  anew at the same bound.  This front is next to the arm's step, so the queue is still empty
  there.  Discharging at a later front would be wrong: a store may refill the queue in between.
- At the front of its restart, if the queue is empty, it does the same.

**The discharging resource.**  Both goals can be met with one lent resource: the UART
invariant's quarter of the mirror at the current state `u`, with the era's certificate
`genCertAt0 g E` and the fact `b < u.wire.length ∨ u.tx = []`.  It guarantees
`b < uartSent σ ∨ ¬ uartQueued σ ∨ g < σ.gen` wherever it is owned.  While era `g` is live, the
quarter agrees with the era's devices, which gives one of the first two.  Otherwise `genBorn g`
and `genStarted g` give `g < σ.gen`.  `promise_discharge_drop` lends the resource and hands it
back.  So the goal as `Readings.lean` states it can be met at the empty queue, and no persistent
witness is needed for either case.

**The fuel.**  A `pops` promise is made with `ℵ + ℵ · ▽`: one large unit for the restart of the
round in which it is made, and a package of one large unit per credit.  At its making the root
allocates a fairness witness of `arm i 0` at the current count, by unfolding `wpDevAt` as
`wpDevAt_bill` does, and fills the witness's package from the promise.

- A refused transmit arm (the receive or the idle arm chosen) gives the witness a credit, which
  releases a large unit for the next restart.
- A granted arm makes the witness stale, and every grant is followed by a renewal: a send
  renews at the restart's front, an empty queue at the arm's front.  So the new promise brings
  a new witness and package.
- Every other step of the root lands below its program, and the ledger pays it.

**Blocked retries.**  No step of a UART's root can be a blocked retry.  Its primitives are
`choose` and two guarded updates, `txArm` and `rxArm`; each update always answers, with a move
faithful to its events (`devBlocked` is false for them).  The disk's root is different: its DMA
write is blocked while a hart's reservation covers the footprint (`devBlocked`, `.dmaWrite`), and
the thread retries in place at a large unit.  Only a fairness witness of `dma i tid` can refill
that.

**The waiting primary.**  It must learn, when the current `pops` is found discharged, that a byte
was sent; an empty-queue renewal must not count.  While its byte `j` is queued, the queue is not
empty, so every renewal is a send.  But the primary cannot see the order of events from a
persistent record alone.  The invariant needs a stamp the primary writes when it starts to wait,
"the waiter has stored `j + 1` bytes", which the root's empty-queue discharge reads.  The
invariant's fact that every stamp is at most the count then gives "all stamped bytes are sent".

### What xv6's devices would need beyond this

The disk's root has two declared arms, poll and drain (`declaredArms`), each needing its own
witness and package.  Its drain moves the durable image, so its rule must also take the lent
durable authority through the client's write permit, as `wpDev_lift_obs_disk` does.  A DMA write
that a reservation blocks needs the witness of `dma i tid` above, with a large unit per retry.
Any device whose link holds a share of its mirror needs the first change above at every step
that moves its state, hart or device.
