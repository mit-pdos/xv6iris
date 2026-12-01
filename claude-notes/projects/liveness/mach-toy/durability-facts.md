# Durability on MachCSL's machine: the facts a toy needs

Only the disk's image survives a power cut.  A toy can write one sector durably with six
stores to the disk's registers and a request that sits in its boot image.  The logic already
has what carries a durable fact across a cut, but it has no ready instance for a client
simpler than xv6's file system, not even for a disk that nobody drives.

Written 2026-12-01 from a read of xv6iris-lean at `050cf0808`.  "Read" marks what the
definitions say; "judgment" marks what was inferred from them.  Paths are under `MachCSL/`
unless they start with `Xv6/`.

## What survives a cut (read)

A power-on keeps the generation, turns the power on, loads the boot image and resets every
device from what it was (`bootShape`, `Lang.lean:422`).

| state | at a power-on | where |
|---|---|---|
| RAM | the boot image | `Lang.lean:414` |
| the store order, views, reservations | cleared | `Lang.lean:415` |
| the harts' registers | the boot program's output | `Lang.lean:416` |
| each device | its own reset | `Dev/Fabric.lean:69` |
| the disk's configuration, interrupt status, in-flight requests, used index, write cache | reset | `Dev/Virtio.lean:262-264` |
| the disk's image `disk` and its capacity | kept | `Dev/Virtio.lean:264` |

The durable state is `VirtioState.disk : Nat → BitVec 8` (`Dev/Virtio.lean:219`), read by
`diskOf` (`DiskOf.lean:26`).  A written sector first sits in a volatile cache, keyed by
sector (`:221`).  `drain` moves one cached sector into the image in one step (`:431`).  Only
the disk's root thread drains, at one arm of its loop (`:583`); no hart step and no other
device changes the image (`hartStep_diskOf`, `DiskOf.lean:136`; `devStep_diskOf`, `:194`).

The disk has two modes.  With the write-cache feature (bit 9 of the driver's features,
`:246`) a write completes while its sector is still cached, and a flush request (type 4,
`:142`) completes only when the cache is empty.  Without it, a write completes only once its
sector has left the cache (`completeOk`, `:414`).  A reset leaves the feature off.

## The smallest durable write (read for the model, judgment for the code)

Leave the features alone, so the disk writes through.  Then a used index of 1 means that the
sector is in the image.

The hart stores to six registers of the disk, at base `0x10001000` (`:94`; semantics
`:293-327`):

| register (offset) | value |
|---|---|
| the descriptor table's address, low word (`0x080`) | the table's address |
| the available ring's address, low word (`0x090`) | its address |
| the used ring's address, low word (`0x0a0`) | its address |
| the queue's size (`0x038`) | 4 |
| queue ready (`0x044`) | 1 |
| status (`0x070`) | 4, driver ready; stored last |

The model reads only the ready bit of the status (`:243`), needs no feature negotiation and
ignores a notification (`:312`): the device polls.  Status goes last, because the device may
pop as soon as the queue is live (`:244`).

The request can be bytes of the boot image, reloaded at every power-on, so each boot submits
the same write again: three descriptors of 16 bytes (header, 512 bytes of data, status
byte; `:148`, `:404`), the available ring with index 1, and the header with type 1 and the
sector (`:477`).  The used ring and the status byte are zero RAM.  They must be RAM: a
device write elsewhere does nothing (`Lang.lean:675-677`).

The device then does this (`:523-588`).  Its root pops the request with two reads of RAM and
forks a task.  The task reads the three descriptors and the header, captures the data into
the cache and writes the status byte.  It waits until the root has drained the sector, then
writes the used element and the used index.  The completion raises the disk's interrupt,
which a kernel with interrupts off ignores.

Judgment: about 12 to 16 instructions, with a loop that polls the used index.  `lui`
sign-extends an address from `0x80000000` up, which is harmless for a 32-bit store, but the
poll's pointer must come from `auipc`.  The poll's load is a rule the toy lacks, as it lacks
the branch.

## How the logic carries durable state (read)

The state interpretation holds the authority over the disk's image as a conjunct outside the
era (`diskFixedInterp`, `Resources.lean:1473`), so both arms of the power thread frame it.
The client's crash predicate owns the fragments, sealed in an invariant that outlives the
eras (`crashPred`, `Resources.lean:361`; `crashInv`, `:1974`).  Adequacy allocates both at
the initial image (`Adequacy.lean:394`).

Only the disk's own lifting rule lends the authority to its caller and takes it back at the
new image (`wpDev_lift_obs_disk`, `WpDev.lean:170`).  The disk's programs are proved through
a derivation system (`DevSig.LeaseD`, `WpDevDisk.lean:195`), in which only one step form may
move the image (`stepD`, `:130`).  A write permit is the client's view shift from the
authority at one image to the authority at the next, giving the crash predicate back
(`diskWritePermit`, `DiskPermit.lean:90`).  Permits that are not timeless travel from a hart
to the disk through `CrashPermInv.lean`.

At every power-on the power thread's rule runs the client's crash hooks (`wp_power`,
`Power.lean:456`): `Hproj` reads a pure fact off the crash predicate at the disk's image and
hands it to the boot; `Hswap` takes the era's mirror variable of the disk and returns half
of it with a receipt of the swap counter.

## What a client must supply, and what is ready

Every client supplies the disk's size, the crash predicate with its allocation, the pure
projection, the mirror, the swap hook and two sync slots (`Adequacy.lean:277-304`), and a
proof of the disk's root thread.  The shortcut for a device that never moves the image
covers the UARTs and the interrupt controller only (`DevDiskInert`, `DiskOf.lean:33`), so
even an idle disk goes through a derivation of its root and of its task program.

| ready | where |
|---|---|
| the trivial sync slots | `Xv6/AppIface.lean:307-309`, two one-line definitions to copy |
| the trivial return hook | `backId`, `Adequacy.lean:796` |
| the trivial trace predicate | `obsPredAt`, `Adequacy.lean:504` |
| the trivial write permit | `diskWritePermit_trivial`, `DiskPermit.lean:98` |
| the task program keeps the image | `Virtio.serve_keepsDisk`, `WpDevDisk.lean:710` |

There is no ready trivial crash predicate or swap hook, and no derivation for an idle disk.
Judgment: a trivial crash predicate must still hold the swap counter's authority and raise
it at each power-on.

## How xv6's theorems state durability (read)

`Xv6.xv6FsAdequacy_closed` (`Xv6/LinkSystemAdequacyClosed.lean:20`) says, of every reachable
state, that the disk's image recovers to a committed file system (`fsBootPure`,
`Xv6/FsBootParams.lean:55`).  That is consistency across crashes.  `Xv6.unionAdequacyClosed`
says, of the trace, that each boot's console output is explained by a state admissible at
the last completed sync (`Xv6/UnionOutPureSync.lean:40`).  That is durability, seen through
the console after a reboot.  The disk emits no event (`Dev/Fabric.lean:104`).

## Liveness of a disk request (read)

No theorem says that a request completes.  `Liveness/Gates.lean` and
`Liveness/DiskProtocol.lean` prove what a proof of it would rest on: an open gate stays open
until its task steps, a task finishes within 16 of its own steps, one task serves one
request.  They assume the kernel's discipline on the disk's registers while a request is in
flight.  Judgment: a completion needs fair scheduling, the device-arm assumption for the
root's pop and drain arms, the visibility assumption for the hart's poll, and the DMA
assumption only if a reservation can cover a byte the disk writes.

## Sizes

| part | lines |
|---|---|
| xv6's proofs of the disk's threads (`Xv6/DiskInv.lean` and five more) | 11,067 |
| xv6's proofs of the driver's functions | 12,748 |
| MachCSL's disk logic (`WpDevDisk`, the DMA leases, `DiskImg`, `CrashPermInv`, `DiskPermit`, `DiskOf`, `AdequacyDisk`) | 3,026 |
| the disk's model (`Dev/Virtio.lean`) | 602 |
