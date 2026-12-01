# Checkpoint M5: the power cut of the toy

The toy's power cut is proved on the crash registry, and the toy's theorem has its first
liveness item on it.  This note says what the cut does, what it rests on, and which choices
are yours to confirm or reverse.  Nothing waits for your answer: the last stage (item 5 and
the assembled theorem) changes nothing in the cut.

State of the lane when this was written (2026-11-30): stage S3 is merged; the full gate is
green; `toy_theorem` gives "no thread is stuck", the two safety items and item 4 from one
premise.  The cut is `wpPower_cut_era` in `Lantana/ToyMach/EraCut.lean` (168 lines with the
namespaces' disjointness).  `docs/toymach.md` §7 and `docs/crash-registry.md` §7 describe it.

## 1. What the cut must do

A power cut crashes the three threads of the current era at once: two harts and the device.
The model accepts a step that crashes a thread only if the step hands in that thread's node
with no obligation below it.  The harts hold obligations when the cut comes: the primary's
promise "the flag is stored" and the secondary's promise "the secondary halts".  So the power
thread, in its own step, must reach the three nodes and discharge every obligation below
them.

## 2. Where the material is

Each era is a *group* of the crash registry: one "always" formula per era, which every thread
of the era and the power thread can open.  While the era is live it holds:

- the nodes of the era's three threads;
- for each pending promise, the registry's half of its assignment, its children and its
  layer, and the persistent part of its until.

After the cut it holds the persistent fact "generation `g` is over".  The power thread also
keeps a record of the era's members, which says exactly which threads have a node in the
registry.

## 3. The statement

```lean
theorem wpPower_cut_era (i : ThreadId) (g : Nat) (γr : CrashRegistry.Names) (E : CoPset)
    (hE : ↑(eraSpec g).N ⊆ E) :
    CrashRegistry.registry (eraSpec g) γr ⊢
      CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗ powerVar g true -∗
      (∀ es, ⌜Eras es g true⌝ -∗ eventsVar es ={⊤, E}=∗
        ▷ (£ 1 ={E, ⊤}=∗ eventsVar (es ++ [.powerOff]) ∗
          (powerVar (g + 1) false -∗ eraOver g -∗ wpPower i))) -∗
      wpPower i
```

The caller gives the registry, the members' record and its half of the power mirror.  It
hands the events' mirror through an update of its own (in the toy: out of the global formula)
and gets it back with `powerOff` appended.  It receives the power mirror at the next
generation, off, and the fact that generation `g` is over.

## 4. What the power thread does, in order

1. Before the step it reads the state interpretation.  Its half of the power mirror shows
   that the generation is `g` and the power is on.
2. The caller's update runs and hands the events' mirror.
3. It opens the era's registry and takes out the three nodes, the registry's halves of the
   promises with their children, and the persistent parts of the promises.  The mask goes
   down to empty.  The registry cannot be dead already: that would say the generation is
   past `g`.
4. The step: the power goes off, the generation becomes `g + 1`.
5. After the step:
   - the generation's lower bound advances, which gives the persistent "generation `g` is
     over";
   - the registry is closed with that fact;
   - the caller's closing returns the events, and the state interpretation is rebuilt;
   - one model update discharges both promises with "generation `g` is over", which meets
     each promise's goal;
   - the three emptied nodes are handed in as the nodes of the crashed threads.
6. The caller gets the power mirror at `(g + 1, off)` and "generation `g` is over".

The crash spends no later credit.  The power thread does no mask reasoning of its own: steps
3 and 5 are two lemmas of the registry (`crash_open`, `crash_close_si`).

## 5. What the rest of the toy does with it

- A hart that opens the registry after the cut finds "generation `g` is over" and ends its
  proof with the rule for a dead thread.
- The registry's record sits in the toy's global formula.  Its reading says, at every
  position of a live era: every registered promise's until holds, and the secondary's promise
  is registered unless the secondary has halted.  Item 4 follows on traces: whenever the
  power is on in generation `g`, eventually the secondary of `g` has halted or the power is
  off.

## 6. Choices for you to confirm or reverse

Each was taken by the session to keep the work moving and is recorded in `OWNER-QUEUE.md`
(rows 12 to 15) and in `LOG.md`.

| # | choice | why | what reversing it costs |
|---|---|---|---|
| 12 | The registry's record of its members is exact, and a member can leave only with the half of that record that the killer (or a shared invariant) holds | otherwise a running member could leave with its node, and the cut could not show that the three nodes are in the registry | the registry's design; no cheap alternative is known |
| 14 | The era's promises are made by the power thread in the update after the power-on's step, not by each hart at its first step | the registry's link "the secondary's promise is registered unless it has halted" must hold from the registry's first moment | item 4 would need an argument that each hart takes a first step |
| 15 | The goals of the promises read "… or generation `g` is over", and the cut discharges them with that persistent fact.  The theorem's form "… or the power is off" is derived on runs, from "a generation ends only by a cut" | a member discharges with a persistent resource (a snapshot of its era), which is also owned in later eras; a guarantee must hold wherever its resource is owned, and "a fact of the live era, or the power is off" does not | every member's discharge would borrow a share of the power mirror from the registry |
| — | The cut drops the left sides of the promises it discharges | you decided this on 2026-11-30; the toy's left sides are all `True`, so nothing is lost | — |

Row 15 touches your decision on row 3 ("the crash takes the momentary fact 'the power is
off'; the registry keeps the persistent 'this generation is over'").  The library does
exactly that: the crash takes any fact.  The toy passes it the persistent fact, for the
reason in the table.

Judgment: row 15 is the one worth your attention.  It fixes the shape of every era-liveness
goal in MachCSL: "the goal, or this generation is over", with `EraLive`'s "or the power is
off" obtained by one lemma on the machine's runs.

## 7. What the cut showed about the library

- Two lemmas of the registry suffice for the step.  A third form was added during the work
  (`crash_close_si`), for a machine whose state interpretation is rebuilt from what its own
  closing returns after the step.  The toy's cut needs it, and MachCSL's will.
- The registry's model updates are at the global temporal interpretation, so the lemmas that
  use it are not generic in the interpretation.  The toy keeps them in files of their own.
- A second client, the test `LantanaTest/CrashGroup/` (a killer that may give up, two
  workers, members that leave), uses the same two lemmas.  Against the hand-written
  invariant of `LantanaTest/Crash/`, its killer's proof is half as long.
