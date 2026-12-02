# Design D5: the durable write, the kernel's new bytes and item 6

The toy kernel gains 16 instructions, 30 in all: six word stores to the disk's registers, a
loop that polls the used index, the third byte `0x43` to the first UART, and the halt.  Item 6
says that at every position, if the first UART has sent the third byte in some era so far, the
disk's sector 1 holds the kernel's 512 bytes of data.  The stage needs nothing new in the model
and no rule of a new kind in the base.  It needs two machine-mode rules that differ from
existing ones only in width or in mode, `wp_m_sw_dev` for the six stores and `wp_m_lhu_auv` for
the poll, and a few lemmas on the disk's ghost map.  The fact that carries durability is a
persistent fragment of the disk's ghost map at the data.  The drain mints it, and the trace
predicate holds it once the third byte is sent; that is how one "always" formula knows both the
history and the image.

Written 2026-12-02 on branch `agent/sub-agent-a92e400b91e76bea3`, from `dc4dc3174`.  The
bytes, the decode facts and the statement are in `toy/MachCSL/KernelElf.lean`,
`toy/MachToy/Addrs.lean`, `toy/MachToy/Kernel.lean`, `toy/MachToy/RulesCheck.lean` and
`toy/MachToy/Spec.lean`.  `cd toy && LEAN_NUM_THREADS=4 lake build +MachToy.Kernel
+MachToy.RulesCheck +MachToy.Spec` is green, with no `sorry`.  Terms are those of the brief
`D5-durable-write-design.md`.

## The kernel's new code

The first 14 instructions do not change.  The primary's old halt at `80000038` becomes the
driver's first instruction.  `t1`, `t2`, `t3` are as before (the flag's address, the value 1
after the flag's store, the first UART); `t4`, `t5`, `t6` are `x29`, `x30`, `x31`.  Every word
below was checked by the model's decoder (`decode_disk` to `decode_done`, `Kernel.lean`).

| address | instruction | word | what it does |
|---|---|---|---|
| `80000038` | `lui t4, 0x10001` | `10001EB7` | `t4` is the disk's registers, `0x10001000` |
| `8000003c` | `addi t5, t1, -0x800` | `80030F13` | `t5` is the descriptor table, `0x80000800` |
| `80000040` | `sw t5, 0x80(t4)` | `09EEA023` | the descriptor table's address |
| `80000044` | `addi t5, t1, -0x7c0` | `84030F13` | `t5` is the available ring, `0x80000840` |
| `80000048` | `sw t5, 0x90(t4)` | `09EEA823` | the available ring's address |
| `8000004c` | `addi t5, t1, 0x100` | `10030F13` | `t5` is the used ring, `0x80001100`; it stays |
| `80000050` | `sw t5, 0xa0(t4)` | `0BEEA023` | the used ring's address |
| `80000054` | `li t6, 4` | `00400F93` | |
| `80000058` | `sw t6, 0x38(t4)` | `03FEAC23` | the queue's size is 4 |
| `8000005c` | `sw t2, 0x44(t4)` | `047EA223` | the queue is ready (`t2` is 1) |
| `80000060` | `sw t6, 0x70(t4)` | `07FEA823` | the status is "driver ready"; stored last |
| `80000064` | `lhu t2, 2(t5)` | `002F5383` | `poll`: a plain load of the used index |
| `80000068` | `beqz t2, poll` | `FE038EE3` | round again while it reads 0 |
| `8000006c` | `li t2, 0x43` | `04300393` | |
| `80000070` | `sb t2, 0(t3)` | `007E0023` | the third byte to the first UART |
| `80000074` | `j .` | `0000006F` | the primary's halt |

Each register holds a true address, computed by one `addi` from the flag's address, which
`auipc` produced.  So the request's addresses do not depend on the code's length, and the code
may grow up to `80000800` without moving them.  The model needs no feature negotiation and
ignores notifications, so the six stores are the whole driver.  With the features left at 0 the
disk writes through: it reports the write complete only once the sector has left its cache for
the image (`Virtio.completeOk`).

## The request in the image

The image grows from 60 to 2688 bytes, all in the kernel's one page.  The part the disk only
reads is image bytes, loaded again at every power-on.  The part it writes is zero RAM past the
image, beside the flag and apart from its word.

| address | bytes | content | kind |
|---|---|---|---|
| `80000000` | 120 | the 30 instructions | image |
| `80000078` | 1928 | zero | image |
| `80000800` | 16 | descriptor 0: the header at `80000860`, 16 bytes, "next" 1 | image |
| `80000810` | 16 | descriptor 1: the data at `80000880`, 512 bytes, "next" 2 | image |
| `80000820` | 16 | descriptor 2: the status byte at `80001080`, 1 byte, device-writable | image |
| `80000830` | 16 | descriptor 3, unused, zero | image |
| `80000840` | 12 | the available ring: flags 0, index 1, first entry 0 | image |
| `80000860` | 16 | the header: type 1 (a write), a reserved word, sector 1 | image |
| `80000880` | 512 | the data: byte `j` is `j` mod 256 | image |
| `80001000` | 8 | the flag | zero RAM |
| `80001080` | 1 | the status byte | zero RAM |
| `80001100` | 36 | the used ring: flags, the used index at `+2`, four entries from `+4` | zero RAM |

`KernelElf.lean` keeps the row format.  Its first page is the four code rows, 60 rows of zero
written as one `List.replicate`, and the 20 rows of the request.

The kernel map does not change.  Its one executable page holds the code and the request; no hart
fetches or loads the request's bytes, and the disk reads them by DMA, which no map governs
(`text_page` holds for the 30 instructions).  The image facts change in one respect: past the
code, the boot image now holds non-zero bytes below `elfEnd = 0x80000a80`.  `Kernel.lean`
states each field the disk reads as an `ImgField` and proves that the image holds it
(`field_availIdx` to `field_data`, read through `bootImage_get?` by `ImgField.Holds.image`).  The
flag, the status byte and the used ring lie past `elfEnd`, so `bootByte_zero` gives their zero
bytes as before (`flag_bootByte`, `status_bootByte`, `used_bootByte`).  The linked
`MachCSL/Liveness/Spec.lean` needs `elfEnd` at most `0x8000a400`, xv6's `started` flag, which
holds.

`Kernel.lean` also states what the model makes of the fields.  `toyCfg` is the disk's
configuration after the six stores, which `drvStores_cfg` (`RulesCheck.lean`) derives from a
reset disk; with it the queue is live and the cache is off (`toyCfg_live`), and the queue's
geometry finds the fields (`toyCfg_geometry`).  The descriptors pass the fetch's checks
(`toyChain`, `descOf_toyDescs`), and the fetch's record is `toyReq` (`toyReq_of_fields`).  The
capture puts the data in the cache at sector 1 (`cacheReq_toyReq`, `bytesOf_toyDataWord`).  A
drain of the same data onto a sector that already holds it leaves the image as it is
(`diskWrite_toyData_self`).

## Item 6

The statement, in `toy/MachToy/Spec.lean`:

```lean
def thirdByte : BitVec 8 := 0x43#8

def thirdSent (es : List Obs) : Prop := thirdByte ∈ obsWire .uart0 es

def sectorWritten (σ : GState) : Prop :=
  Virtio.diskRead (diskOf σ.m.devs) (Virtio.sectorSize * toySector) Virtio.sectorSize = toyData

def writeDurable : TrProp Pos :=
  □ₜ TrProp.stateEvents fun σ es _ => thirdSent es → sectorWritten σ
```

In words: always, if the bytes the first UART has sent over all eras include `0x43`, the 512
bytes of sector 1 of the durable image are the kernel's data.  `obsWire .uart0 es` is the bytes
the first UART has sent in the events so far.  Every one of them lies in some era, because the
powered-off machine emits nothing but a power-on.  `toySector` (1) and `toyData` are in
`Addrs.lean`, where the kernel's side reads them too.

`ToySpec` gains the sixth conjunct.  Item 2 now allows three bytes: in each era the first
UART's bytes are a prefix of `toyBytes = [0x41, 0x42, 0x43]`.  Under item 2 the trigger is
equivalent to "some era's bytes number three", so either reading of "the third byte" gives the
same theorem.

The vacuity checks, in the file's manner.  The trigger can hold (`thirdSent_threeBytes`, with
`eventsWellFormed_threeBytes`) and is false at the start (`not_thirdSent_nil`).  The conclusion is
false on a blank disk (`not_sectorWritten_blank`).  The bundle assumes nothing of the disk's
first image, so the check takes the blank image that adequacy may start from
(`not_sectorWritten_initial`).  The conclusion can hold: the drain of the kernel's sector onto
any image establishes it (`sectorWritten_of_drain`).  Item 6 is false on the run that stays at a
position whose events hold the third byte and whose sector does not hold the data
(`not_writeDurable_constRun`).  So a kernel that sends the third byte without the write does not
satisfy it.  A kernel that never sends the third byte does; item 6 is a safety property.

## Where the durable fact lives

Item 6 is read from one "always" formula, so one invariant's content must know both the
history so far and the disk's image.  The history is known only to the holder of the client's
half of the history variable (`obsFrag`).  That half must stay in the trace predicate, because
the UART's step permits and the power thread's hooks open the trace invariant to append
events.  So the always formula is the trace invariant itself.  Lantana's
`alwaysIGuar_register` registers it at adequacy's birth, before the first power-on, so the
formula covers every position.

The image is known only through the disk's ghost map.  The state interpretation holds its
authority at the machine's image (`diskFixedInterp`), and the crash predicate owns its
fragments.  The trace predicate cannot hold a full fragment of the sector usefully.  It would
have to follow every later drain, and the UART, which appends the third byte, would still need
evidence that the sector holds the data at that moment.  The evidence must also last: item 6
speaks of every later position, in later eras, across drains the trace predicate never sees.

A persistent fragment of the ghost map is that evidence.  `sectorDone` is the 512 bytes of
sector 1 as discarded fragments at the data.  A discarded fragment freezes the authority at its
bytes for ever, so at every later position the state interpretation's image agrees with it.
Every later drain writes the same data, and `diskWrite_toyData_self` shows that such a drain
leaves the image unchanged, so the frozen bytes never block a step.

`sectorDone` travels as follows.

1. The crash predicate owns the sector's full fragments until the first drain of the sector.
   That drain, through the toy's write permit, updates them to the data and discards them.  The
   permit hands `sectorDone` to the disk's invariant.
2. The disk's invariant keeps a clause: once the request is captured and its sector has left
   the cache, `sectorDone`.  At the completion gate the serving task learns from
   `Virtio.completeOk` that the sector has left the cache, and so takes `sectorDone`.
3. At the completion step the task writes the used index.  The used index's byte histories sit
   in the disk's invariant with the clause "if the disk has written them, `sectorDone`".
4. The primary's poll reads the used index through the disk's invariant.  A load that reads
   anything but 0 read the disk's write, and gives `sectorDone`.
5. The store of `0x43` puts `sectorDone` into the first UART's invariant, with the byte.
6. The UART's step permit emits `0x43` from that invariant and restores the trace predicate's
   clause "if the third byte is sent, `sectorDone`".

`TraceHook'` lends the image's authority at each power event, but this design does not need it.
The trace predicate never reads the image itself; it holds `sectorDone`, and the guarantee reads
the image from the state interpretation.

## The proof plan

Sizes are judgments, in lines of Lean.

**The two rules.**  `wp_m_sw_dev` is `wp_m_sb_dev` (`toy/MachCSL/WpMmodeDev.lean`) at width 4:
the machine-mode stage `swp_checked_mem_write_dev4_M` beside the byte one, with the device leaf
of `MachCSL/WpSmodeDev4.lean` (`devWordOk`).  `wp_m_lhu_auv` is `wp_m_ld_auv`
(`toy/MachCSL/WpMmodeShared.lean`) at width 2 and unsigned: the stage `load2` beside `load8`,
using the leaf `swp_sail_mem_read_plain_auv` as it is.  `RulesCheck.lean` pins the seven
instructions, the registers the stores reach (`drvStores_decode`) and the halfword the poll reads
(`noRule_lhu`).  About 400.

**The disk's ghost map.**  Three lemmas beside `MachCSL/DiskImg.lean`, in a new toy file: a
write of a range under the sized authority (`diskImgSized_write` needs the whole disk's
fragment), the discard of a range's fragments, and the agreement of discarded fragments with the
authority.  About 150.

**The crash predicate.**  `crashPred := (the sector's full fragments at some bytes ∨ sectorDone)
∗ the swap counter's authority`.  Its birth keeps sector 1's fragments of the full set adequacy
allocates and drops the rest.  No other byte of the image ever moves, because the disk's cache
holds only sector 1 with the data.  The projection says nothing, as in `Slots.lean`.  The swap
is `toyCrash_swap` with the disk part framed, and the mirror is the empty view.  The write
permit is a closed lemma, `⊢ □ diskWritePermit gd (some (512, toyData)) sectorDone`.  No permit
channel (`CrashPermInv.lean`) is needed, since every drain writes the same data.  About 300.

**The disk with one request.**  The disk's invariant, per era, beside its mirror:

- a stage token, half here and half with the primary, which pins the configuration to the
  stage of the driver's six stores;
- the request's state: popped or not, its phase, the cache holding only sector 1 with the
  data, the used index at most 1;
- the clause of step 2 above;
- the byte histories the disk writes, with their contents.

The root's derivation over `DevM.LeaseD` (`toy/MachCSL/WpDevDisk.lean`) has two arms that do
work.  The pop reads the available ring's index and first entry through read-only image bytes.
Its guard step takes the status byte's and the used entry's histories out of the invariant, and
the fork hands them to the serving task.  The drain is the `stepD` arm.  Its first phase opens
the crash invariant (the derivation's environment holds it), and its second phase runs the write
permit with the lent authority.  The serving task's derivation reads the three descriptors and
the header's two fields (`dmaReadV`, pinned by the image bytes), captures the data (a step),
writes the status byte, passes the gate, writes the used entry, and completes with the used
index's write.  Every arm the derivation needs exists.  It rests on `Kernel.lean`'s request
facts, the DMA leases (`MachCSL/WpDevDma.lean`, `WpDevDmaStepV.lean`) and the crash predicate.
About 1,500, in two tasks: the invariant and the root, then the task.

The memory the disk reads and writes:

| bytes | the disk | held by |
|---|---|---|
| the ring's index and first entry, the descriptors, the header, the data | reads | read-only image bytes (`imgBytes`), persistent, minted at each power-on from the era's memory cells as the code's bytes are |
| the status byte | writes | the disk's invariant until the pop, then the serving task |
| the used entry, `80001104` to `8000110b` | writes | the same |
| the used index, `80001102` and `80001103` | writes | the disk's invariant, for ever; the primary's poll reads it there |

**The primary's driver.**  A lemma from `pcDisk` to the halt, at the empty bill: the primary's
promise (item 3) is discharged at the flag's store, so the rules are those of today.  Each of
the six stores opens the disk's invariant through `devWriteAU .virtio off 4 w Ψ` and moves the
stage token; the store is defined at every stage (`drvStores_cfg`).  The poll opens the same
invariant through `readAUv`, whose result is "read 0, or `sectorDone`"; the branch's fall-through
arm has `sectorDone`.  It rests on the two rules and on the disk's invariant's definition.  The
third byte's accessor can be a premise, so this task does not wait for M3.  About 500.

**The third byte's permit.**  The first UART's invariant gains the clause "`0x43` is not in the
transmit queue, or `sectorDone`".  The store's accessor for `0x43` asks for `sectorDone` to set
it.  The step permit at the transmit arm that sends `0x43` takes it from there into the trace
predicate.  It extends M3's pinned UART (`Devices.lean` describes that change).  About 200.

**Item 6 as one "always" formula.**  The trace predicate gains the clause "the third byte is not
sent, or `sectorDone`" beside M3's content.  Power events and the user-boundary events leave
`obsWire .uart0` unchanged, so its hooks keep the clause.  The guarantee is
`guar_stateEvents` (`Lantana/Trace/GuaranteeRules.lean`): beside the state interpretation, the
content gives item 6's predicate.  `obsAgree` makes the client's history the events so far; if
the third byte is among them, the clause gives `sectorDone`, which agrees with
`diskFixedInterp` on the sector.  `alwaysIGuar_register` at the birth and `guar_alwaysIGuar`
give the "always", whose external reading is `writeDurable`.  Item 2 reads the same invariant,
so one registration whose reading is the conjunction of the two serves both.  About 250.

**The assembly.**  At each power-on the boot client mints the request's read-only bytes from the
era's memory cells, puts the zero-RAM histories in the disk's invariant, allocates the stage
token, and allocates the new disk invariant in place of the idle one.  The primary's proof
(`Harts.lean`) runs the driver lemma at `pcDisk`.  Item 1 again, and item 6 through adequacy.
It rests on the power thread's rule (P1), the boot of T1d, and everything above.  About 500.

## The order of tasks

| task | content | size | rests on | beside M2 and M3 |
|---|---|---|---|---|
| R3 | `wp_m_sw_dev`, `wp_m_lhu_auv`, in new overlay files | 400 | the rules of R1, R2 | yes |
| K2 | the ghost map's lemmas, the crash predicate, the write permit | 450 | `DiskImg.lean`, `DiskPermit.lean` | yes |
| D6a | the disk's invariant and the root's derivation | 700 | K2, the request facts | yes |
| D6b | the serving task's derivation and the disk's safety | 800 | D6a | yes |
| H2 | the primary's driver, from `pcDisk` to the halt | 500 | R3, D6a's definitions | yes, with the third byte's accessor as a premise |
| U3 | the third byte on the UART, its step permit | 200 | M3's pinned UART | after M3 |
| O3 | the trace predicate's clause and item 6's always formula | 250 | M3's trace predicate | the guarantee lemma beside; the rest after M3 |
| B5 | the boot, the primary's proof, items 1 and 6 closed | 500 | P1, T1d, all above | after M2, M3 and P1 |

R3, K2 and D6a can start now, one prover each; D6b and H2 follow.  None of them touches a file
that M2 or M3 changes: the rules go in new files, and the driver is a lemma of its own that the
primary's proof calls at `pcDisk`.

## What the stage leaves out

Item 6 is safety.  A run in which the write never completes satisfies it, and no item says that
the third byte is ever sent.  The stage also leaves out the disk's write-cache mode and the flush,
more than one request, reuse of a ring entry, a reset of the disk by the driver, reads, and the
disk's interrupt: the primary polls with interrupts off.

The liveness of the write is xv6's fourth target in small, as the plan says.  It would need the
device-arm assumption for the root's pop and drain arms with fair scheduling of the root and the
task, promises for both arms, and a promise made at the fork for the task's completion
(`DevForkRule`, `toy/MachCSL/PowerSpec.lean`).  The primary's poll would be a hart that waits for
a device's promise, with the visibility assumption for the load of the used index.  The DMA
assumption is not needed, because no hart holds a reservation.

## The hypothesis

The hypothesis holds.  No device step needs a rule of a new kind: the disk's root and task go
through the existing arms of `DevM.LeaseD`, and the drain through `stepD`.  Two kinds of
instruction need rules that do not exist, and each rule differs from an existing one in width
or in mode only:

| instructions | rule | differs from |
|---|---|---|
| the six `sw` to the disk's registers | `wp_m_sw_dev` | `wp_m_sb_dev` in width; `wp_s_sw_dev` in mode |
| `lhu t2, 2(t5)` | `wp_m_lhu_auv` | `wp_m_ld_auv` in width; `wp_s_lhu_aur` in mode |

No fact of `durability-facts.md` that this design rests on is false.  Four statements are stale
or loose.

- "The poll's load is a rule the toy lacks, as it lacks the branch": the branch has a rule since
  R1 (`wp_m_beqz`).  The note omits that the word stores to the disk's registers lack a rule too.
- "There is no ready trivial crash predicate or swap hook, and no derivation for an idle disk":
  T1b and `Slots.lean` have since added them (`toyCrash`, `toyCrash_swap`, `idle_leaseD`).
- "The model reads only the ready bit of the status": a store of 0 to the status resets the
  disk (`Virtio.write`); otherwise bit 2 alone is read.
- Its line numbers in `Resources.lean` are the main tree's.  In the overlay `diskFixedInterp`
  is at line 1518 and `crashInv` at 2021.

## What fails on the branch

`toy/MachToy/Harts.lean` fails at line 298, the primary's old halt.  There `halt_safe ...
pcHalt (by rfl)` asks that the text hold `j .` at `80000038`, which now holds `lui t4`.
`pcHalt` is kept as another name of `pcDisk` (`Addrs.lean`), so `Flag.lean`'s `flag_store`,
which ends at `pcHalt`, is unchanged; by reading, it and `Devices.lean` still compile.  They were
not built, as the brief asks.  `Disk.lean` still compiles too, but its invariant, an idle disk,
no longer fits a kernel that drives the disk; D6 replaces it.  `Boot.lean`, `Slots.lean` and
`Safe.lean` were out of the build before and stay so.
