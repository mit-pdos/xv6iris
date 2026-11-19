/-
Weak/Prom: **spike S-0 run 2, the assembled `mpFF` and its PER-CLASS EMISSION LEMMAS** (brief items (1), (3), (4);
`~/dev/weak-orch/promising/SailScope.md` §1 L2, L3 (c); [OWN.P20], [OWN.P21]).

## (1) The binary
`mpCode h` = MachSail.lean's assembler output for `Lit.mpFF.prog h` (relocation `OFF = 0x80000000`, code at
`codeBase h`; `mpCode_asm`, checked by the kernel) followed by the END IDIOM `j .` (`jType 0 0`; MachSail's
`asmInstr (.jmp _)` refuses a non-forward target).  Hart 0 at `0x80400000`: `sw x5,0(x6); fence w,w; sw x5,0(x7);
j .`; hart 1 at `0x80410000`: `lw x5,0(x6); fence r,rw; lw x7,0(x8); j .`.  Locations relocated: x = `0x80001000`,
y = `0x80002000`.  No `li` (initial registers carry the relocated addresses, as MachSail's start state: 0 extra
instructions).  `mpText` is the text image (the code bytes only), `mpImg` the machine image (text, zero elsewhere:
MachSail.lean `mkImg` for this test).  START STATE `mpRegs h`: the platform's power-on file (`bootF h`, MachSail
`bootX`) with the pinned registers of `pinAt h (codeBase h) false` written over it: `PC := codeBase h` and the test's
GPRs (hart 0: x5 = 1, x6 = x, x7 = y; hart 1: x6 = y, x8 = x); every other pin is the power-on value
(`boot_pins`, kernel-checked), so `mpRegs h` IS the power-on file with `PC` and the GPRs set.

## (3) Emission lemmas, (4) the quiet platform
`em0 k`/`em1 k` (per position `k` of hart 0/1, per `mt` (`mip.MTIP` set yet) and per tick): from an instruction
boundary whose file agrees with the PINS `pinAt h pc mt` (`agree`), the Sail cycle `riscvStep tick` walks (`wk`)
to exactly the templates `tm0 k la ++ tickTm tick` (fetch at `pc` of the image word, `LCtrl []`, then the store
/ fence / load + `LRegW rd [DLdRes, DReg rs1]` / second `LCtrl` of `j .`; the tick's `LRegW mtime []`, `LRegW mip
[]`), at the next position's pins (`pinAt h pc' (mt || tick)`), with a clean boundary channel.  SYMBOLIC in: the
loaded data (the stream `la`), and every register outside the pins (`minstret`, `mcycle`, `mtime`, `nextPC`,
`minstret_increment`, hart 1's x5/x7, and every register the cycle never reads).
THE QUIET-PLATFORM INVARIANT is the pin set itself: it is preserved by every cycle INCLUDING the tick (the pins
other than `PC`/`mip` are never written, `mip ∈ {0, 0x80}`), and under it `dispatchInterrupt` returns `none`
(no `Step_Pending_Interrupt` arm is taken: the walk would emit the trap's labels and fail the kernel check).  The
pins include `mstatus = 0x0000000a00000000` (MIE = 0), `mie = 0`, `cur_privilege = Machine`, `mtimecmp = 0`:
POWER-ON VALUES, no premise (R1 passes, re-confirmed in Lean).
Each lemma is cut at `cyHead`/`cyTail` (`riscvStep_split`): the head is walked by the kernel at the closed
representative `rep P` and moved to `f` (`wkX_transfer`), the tail at a symbolic file (`em_compose`).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SailS0WalkX
import Weak.Prom.MachSail
import Weak.Prom.RefTests
import MachCSL.UCycleDefs

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions
open Weak (Image Dsrc paZ)
open Weak.Prom Weak.Prom.PF Weak.Prom.HL Weak.Prom.SailLit
open PLabel

/-! ## 1. The binary, the images, the start state -/

/-- The relocated locations (`Lit.X + OFF`, `Lit.Y + OFF`). -/
def aX : Nat := 0x80001000
def aY : Nat := 0x80002000

/-- The words at `codeBase h`: the assembler's, then `j .`. -/
def mpCode : Nat → List Nat
  | 0 => [0x00532023, 0x0110000f, 0x0053a023, 0x0000006f]
  | 1 => [0x00032283, 0x0230000f, 0x00042383, 0x0000006f]
  | _ => []

/-- **The assembler check**: `mpCode h` is MachSail.lean's assembly of `Lit.mpFF`'s hart `h` (at the relocated
locations) followed by `j .`, which sits at the assembler's end address. -/
theorem mpCode_asm0 : asmProg [Ref.Lit.X, Ref.Lit.Y] 0 (Ref.Lit.mpFF.prog 0) =
    .ok ([0x00532023, 0x0110000f, 0x0053a023], codeBase 0 + 12) ∧ jType 0 0 = 0x0000006f := ⟨by kernel_rfl, by kernel_rfl⟩
theorem mpCode_asm1 : asmProg [Ref.Lit.X, Ref.Lit.Y] 1 (Ref.Lit.mpFF.prog 1) =
    .ok ([0x00032283, 0x0230000f, 0x00042383], codeBase 1 + 12) := by kernel_rfl
theorem reloc_xy : reloc [Ref.Lit.X, Ref.Lit.Y] Ref.Lit.X = aX ∧ reloc [Ref.Lit.X, Ref.Lit.Y] Ref.Lit.Y = aY :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- Byte `o` of a word list (little-endian). -/
def wByte (ws : List Nat) (o : Int) : BitVec 8 := BitVec.ofNat 8 (((ws[(o / 4).toNat]?).getD 0) >>> (8 * (o % 4).toNat))

/-- THE TEXT IMAGE: the code bytes of both harts, nothing elsewhere. -/
def mpText : Image := fun a =>
  if (codeBase 0 : Int) ≤ a ∧ a < codeBase 0 + 16 then some (wByte (mpCode 0) (a - codeBase 0))
  else if (codeBase 1 : Int) ≤ a ∧ a < codeBase 1 + 16 then some (wByte (mpCode 1) (a - codeBase 1))
  else none

/-- THE MACHINE IMAGE: the text, zero elsewhere (x and y hold 0). -/
def mpImg : Image := fun a => some ((mpText a).getD 0#8)

/-- `mip.MTIP` set (after the first tick: `mtimecmp = 0`) or not. -/
def mipv (mt : Bool) : BitVec 64 := if mt then 0x80#64 else 0#64

/-- THE CONFIGURATION PINS: every register a cycle of these instructions reads, other than `PC`, `mip`, the GPRs
and the counters, at its power-on value (`boot_pins`). -/
def cfgPin : RegPin
  | .cur_privilege => some .Machine
  | .mcountinhibit => some 0#32
  | .minstretcfg => some 0#64
  | .mcyclecfg => some 0#64
  | .hart_state => some (.HART_ACTIVE ())
  | .misa => some 0x8000000000141105#64
  | .mideleg => some 0#64
  | .sig_meip => some 0#1
  | .sig_seip => some 0#1
  | .mie => some 0#64
  | .mstatus => some 0x0000000a00000000#64
  | .pma_regions => some bootPMA
  | .pmpcfg_n => some (Vector.replicate 64 0#8)
  | .pmpaddr_n => some (Vector.replicate 64 0#64)
  | .htif_tohost_base => some none
  | .elp => some 0#1
  | .mseccfg => some 0#64
  | .mtimecmp => some 0#64
  | .menvcfg => some 0#64
  | _ => none

/-- The pins with the hart's GPRs (hart 0: x5 = 1, x6 = x, x7 = y; hart 1: x6 = y, x8 = x). -/
def gprPin : Nat → RegPin
  | 0 => ((cfgPin.set .x5 1#64).set .x6 (BitVec.ofNat 64 aX)).set .x7 (BitVec.ofNat 64 aY)
  | _ => (cfgPin.set .x6 (BitVec.ofNat 64 aY)).set .x8 (BitVec.ofNat 64 aX)

/-- THE BOUNDARY PINS of hart `h` at `pc` (the quiet-platform invariant with the program counter). -/
def pinAt (h : Nat) (pc : BitVec 64) (mt : Bool) : RegPin := ((gprPin h).set .PC pc).set .mip (mipv mt)

/-- A file with the pins written over it. -/
def pf (P : RegPin) (f : RegFile) : RegFile := fun r => (P r).getD (f r)

/-- A file agrees with the pins. -/
def agree (P : RegPin) (f : RegFile) : Prop := ∀ r v, P r = some v → f r = v

theorem pf_eq {P : RegPin} {f : RegFile} (h : agree P f) : pf P f = f := by
  funext r; unfold pf
  cases e : P r with
  | none => rfl
  | some v => exact (h r v e).symm

theorem agree_pf (P : RegPin) (f : RegFile) : agree P (pf P f) := fun r v e => by simp only [pf, e, Option.getD_some]

/-- The power-on file of hart `h` (MachSail.lean `bootX`). -/
def bootF (h : Nat) : RegFile :=
  ((bootRun (bootProg (BitVec.ofNat 64 h) bootPMA) Vtest.zeroRegs).map (·.2)).getD Vtest.zeroRegs

/-- **THE START STATE** of hart `h`. -/
def mpRegs (h : Nat) : RegFile := pf (pinAt h (BitVec.ofNat 64 (codeBase h)) false) (bootF h)

/-- The configuration pins are the power-on values (R1: `mstatus.MIE = 0`, `mie = 0`, M-mode, … at boot). -/
theorem boot_pins (h : Nat) (hh : h = 0 ∨ h = 1) :
    bootF h .cur_privilege = .Machine ∧ bootF h .mcountinhibit = 0#32 ∧ bootF h .minstretcfg = 0#64 ∧
    bootF h .mcyclecfg = 0#64 ∧ bootF h .hart_state = .HART_ACTIVE () ∧ bootF h .misa = 0x8000000000141105#64 ∧
    bootF h .mideleg = 0#64 ∧ bootF h .sig_meip = 0#1 ∧ bootF h .sig_seip = 0#1 ∧ bootF h .mie = 0#64 ∧
    bootF h .mstatus = 0x0000000a00000000#64 ∧ bootF h .pma_regions = bootPMA ∧
    bootF h .pmpcfg_n = Vector.replicate 64 0#8 ∧ bootF h .pmpaddr_n = Vector.replicate 64 0#64 ∧
    bootF h .htif_tohost_base = none ∧ bootF h .elp = 0#1 ∧ bootF h .mseccfg = 0#64 ∧ bootF h .mtimecmp = 0#64 ∧
    bootF h .menvcfg = 0#64 ∧ bootF h .mip = 0#64 := by
  rcases hh with rfl | rfl <;>
    exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
      by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
      by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-! ## 2. Cutting a cycle -/

/-- The head of a cycle: prelude, dispatch, fetch, decode, execute, the step's arm (MachCSL UCycleDefs). -/
noncomputable def cyHead : SailM Bool :=
  ucPrelude >>= fun hs => ucBody hs >>= fun st => ucArm st >>= fun _ => pure (ucRetired st)

/-- The tail: `tick_pc`, the `minstret` bump, the optional clock tick. -/
def cyTail (ret tick : Bool) : SailM Unit := ucEpilogue ret >>= fun _ => if tick then tick_clock () else pure ()

theorem riscvStep_split (tick : Bool) : riscvStep tick = cyHead >>= fun ret => cyTail ret tick := by
  simp only [riscvStep, uc_tryStep_eq, cyHead, cyTail, ucFinish, bind_assoc, pure_bind]

/-- The closed representative of the pins. -/
def rep (P : RegPin) : RegFile := pf P Vtest.zeroRegs

/-- The tail's pins. -/
def tailPin (P : RegPin) (npc : BitVec 64) : RegPin := (P.set .nextPC npc).set .minstret_increment true

/-- What the head's kernel check reports. -/
def sumH (P : RegPin) (r : XRes Bool) :=
  (r.1, r.2.1, r.2.2.2.2.1, r.2.2.2.1, r.2.2.2.2.2.2, r.2.2.1 .nextPC, r.2.2.1 .minstret_increment,
    r.2.2.2.2.2.1.all (fun q => (P q).isSome))

/-- What the tail's kernel check reports. -/
def sumT (r : XRes Unit) := (r.2.1, r.2.2.2.2.1, r.2.2.2.1, r.2.2.1 .PC, r.2.2.1 .mip)

theorem RegPin.set_same' (P : RegPin) (r : Register) (v : RegisterType r) : P.set r v r = some v := by
  simp [RegPin.set]

theorem RegPin.set_ne (P : RegPin) {r q : Register} (v : RegisterType r) (h : q ≠ r) : P.set r v q = P q := by
  simp [RegPin.set, h]

theorem all_mem {l : List Register} {p : Register → Bool} (h : l.all p = true) {r : Register} (hr : r ∈ l) :
    p r = true := List.all_eq_true.1 h r hr

/-- **THE COMPOSITION** of a head and a tail check into an emission lemma. -/
theorem em_compose {F : Image} {P P' : RegPin} {la la' : LAns} {T Tt : List Tm} {W Wt : List Register}
    {ix ixt : Ix} {npc pc' mip' : BitVec 64} {tick : Bool}
    (hH : (wkX F la (rep P) ixNone [] cyHead).map (sumH P) = some (true, T, W, ix, la', npc, true, true))
    (hT : ∀ rs, (wkX F la' (pf (tailPin P npc) rs) ix W.reverse (cyTail true tick)).map sumT =
      some (Tt, Wt, ixt, pc', mip'))
    (hn : (W.contains .nextPC && W.contains .minstret_increment) = true)
    (hWh : W.all (fun r => r == .nextPC || r == .minstret_increment || (P r).isNone) = true)
    (hW : (W ++ Wt).all (fun r => r == .PC || r == .mip || (P r).isNone) = true)
    (hP' : ∀ r, r ≠ .PC → r ≠ .mip → P' r = P r) (hpc : P' .PC = some pc') (hmip : P' .mip = some mip')
    (f : RegFile) (hf : agree P f) :
    ∃ g, wk F la f ixNone (riscvStep tick) = some (T ++ Tt, g, ixt, W ++ Wt) ∧ agree P' g := by
  obtain ⟨⟨x1, t1, g1, i1, w1, rd1, l1⟩, e1, hs1⟩ := Option.map_eq_some_iff.1 hH
  simp only [sumH, Prod.mk.injEq] at hs1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hnpc, hminc, hrd⟩ := hs1
  obtain ⟨g2, e2, hg2⟩ := wkX_transfer F cyHead la (rep P) f ixNone [] _ _ _ _ _ _ _ e1
    (fun r hr => by
      have := all_mem hrd hr
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this
      show pf P Vtest.zeroRegs r = f r
      rw [agree_pf P _ r v hv, hf r v hv]) (fun r hr => by cases hr)
  have hfr2 := wkX_frame F cyHead la f ixNone [] _ _ _ _ _ _ _ e2
  have hag2 : agree (tailPin P npc) g2 := by
    intro r v hv
    have hn' := hn
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hn'
    by_cases r1 : r = .minstret_increment
    · subst r1; simp only [tailPin, RegPin.set_same', Option.some.injEq] at hv; subst hv
      rw [hg2 _ (.inl hn'.2), hminc]
    by_cases r2 : r = .nextPC
    · subst r2; simp only [tailPin, RegPin.set_ne _ _ r1, RegPin.set_same', Option.some.injEq] at hv; subst hv
      rw [hg2 _ (.inl hn'.1), hnpc]
    simp only [tailPin, RegPin.set_ne _ _ r1, RegPin.set_ne _ _ r2] at hv
    have hnot : r ∉ w1 := fun hm => by
      have := all_mem hWh hm
      simp [r1, r2, hv] at this
    rw [hfr2 r hnot, hf r v hv]
  have hT' := hT g2
  rw [pf_eq hag2] at hT'
  obtain ⟨⟨x3, t3, g3, i3, w3, rd3, l3⟩, e3, hs3⟩ := Option.map_eq_some_iff.1 hT'
  simp only [sumT, Prod.mk.injEq] at hs3
  obtain ⟨rfl, rfl, rfl, hpc3, hmip3⟩ := hs3
  have hfr3 := wkX_frame F (cyTail true tick) l1 g2 i1 w1.reverse _ _ _ _ _ _ _ e3
  refine ⟨g3, ?_, ?_⟩
  · rw [wk_eq_wkX F _ la f ixNone [], riscvStep_split, wkX_bind, e2]
    simp only [xcont, List.append_nil, e3, xwrap_some]
    rfl
  · intro r v hv
    by_cases r1 : r = .PC
    · subst r1; rw [hpc] at hv; cases hv; exact hpc3
    by_cases r2 : r = .mip
    · subst r2; rw [hmip] at hv; cases hv; exact hmip3
    rw [hP' r r1 r2] at hv
    have hnot : r ∉ w1 ++ w3 := fun hm => by
      have := all_mem hW hm
      simp [r1, r2, hv] at this
    rw [List.mem_append, not_or] at hnot
    rw [hfr3 r hnot.2, hfr2 r hnot.1, hf r v hv]

/-! ## 3. The per-position data -/

/-- The tick's templates (`mtime`, `mip`: tracked CSRs 49, 41; `mcycle` is untracked). -/
def tickTm (tick : Bool) : List Tm := if tick then [.lab (LRegW 49 []), .lab (LRegW 41 [])] else []

/-- The tick's writes. -/
def tickW (tick : Bool) : List Register := if tick then [.mcycle, .mtime, .mip] else []

/-- The channel at the end of an instruction: the announced bits. -/
def ixAt (w : BitVec 32) : Ix := { ixNone with bits := some w }

/-- The fetch template at `pc` of the word `w`. -/
def fetchTm (pc : Int) (w : BitVec 32) : Tm := .rd 4 w (fun tvs => LIFetch pc tvs)

/-- The head templates of hart 0 at position `k` (load data from the stream `la`). -/
def tm0 (k : Nat) (la : LAns) : List Tm :=
  match k with
  | 0 => [fetchTm 0x80400000 0x00532023#32, .lab (LCtrl [])] ++ [.lab (LStore false false 0x80001000 [1#8, 0#8, 0#8, 0#8] [.DReg 6] [.DReg 5])]
  | 1 => [fetchTm 0x80400004 0x0110000f#32, .lab (LCtrl [])] ++ [.lab (LFence false true false true)]
  | 2 => [fetchTm 0x80400008 0x0053a023#32, .lab (LCtrl [])] ++ [.lab (LStore false false 0x80002000 [1#8, 0#8, 0#8, 0#8] [.DReg 7] [.DReg 5])]
  | _ => [fetchTm 0x8040000c 0x0000006f#32, .lab (LCtrl [])] ++ [.lab (LCtrl [])]

/-- The head writes of hart 0 at position `k`. -/
def wh0 (k : Nat) : List Register :=
  match k with
  | 0 => [.minstret_increment, .nextPC]
  | 1 => [.minstret_increment, .nextPC]
  | 2 => [.minstret_increment, .nextPC]
  | _ => [.minstret_increment, .nextPC, .nextPC]

/-- The pc of hart 0 at position `k`, and the next position. -/
def pc0 (k : Nat) : BitVec 64 := BitVec.ofNat 64 (codeBase 0 + 4 * min k 3)
def lr0 (k : Nat) (la : LAns) : LAns := la

/-- The head templates of hart 1 at position `k` (load data from the stream `la`). -/
def tm1 (k : Nat) (la : LAns) : List Tm :=
  match k with
  | 0 => [fetchTm 0x80410000 0x00032283#32, .lab (LCtrl [])] ++ [.rd 4 (wordOf (la 0) 4) (fun tvs => LLoad false false 0x80002000 tvs [.DReg 6]), .lab (LRegW 5 [.DLdRes, .DReg 6])]
  | 1 => [fetchTm 0x80410004 0x0230000f#32, .lab (LCtrl [])] ++ [.lab (LFence true false true true)]
  | 2 => [fetchTm 0x80410008 0x00042383#32, .lab (LCtrl [])] ++ [.rd 4 (wordOf (la 0) 4) (fun tvs => LLoad false false 0x80001000 tvs [.DReg 8]), .lab (LRegW 7 [.DLdRes, .DReg 8])]
  | _ => [fetchTm 0x8041000c 0x0000006f#32, .lab (LCtrl [])] ++ [.lab (LCtrl [])]

/-- The head writes of hart 1 at position `k`. -/
def wh1 (k : Nat) : List Register :=
  match k with
  | 0 => [.minstret_increment, .nextPC, .x5]
  | 1 => [.minstret_increment, .nextPC]
  | 2 => [.minstret_increment, .nextPC, .x7]
  | _ => [.minstret_increment, .nextPC, .nextPC]

/-- The pc of hart 1 at position `k`, and the next position. -/
def pc1 (k : Nat) : BitVec 64 := BitVec.ofNat 64 (codeBase 1 + 4 * min k 3)
def lr1 (k : Nat) (la : LAns) : LAns := if k = 0 ∨ k = 2 then la.tl else la

/-! ## 4. The kernel checks (head at the closed representative, tail at a symbolic file) -/

set_option maxHeartbeats 0 in
theorem hd0_0_false (la : LAns) : (wkX mpText la (rep (pinAt 0 0x80400000#64 false)) ixNone [] cyHead).map
    (sumH (pinAt 0 0x80400000#64 false)) = some (true, tm0 0 la, wh0 0, ixAt 0x00532023#32, la, 0x80400004#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_0_false_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400000#64 false) 0x80400004#64) rs)
    (ixAt 0x00532023#32) (wh0 0).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x00532023#32, 0x80400004#64, mipv false) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_0_false_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400000#64 false) 0x80400004#64) rs)
    (ixAt 0x00532023#32) (wh0 0).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x00532023#32, 0x80400004#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd0_0_true (la : LAns) : (wkX mpText la (rep (pinAt 0 0x80400000#64 true)) ixNone [] cyHead).map
    (sumH (pinAt 0 0x80400000#64 true)) = some (true, tm0 0 la, wh0 0, ixAt 0x00532023#32, la, 0x80400004#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_0_true_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400000#64 true) 0x80400004#64) rs)
    (ixAt 0x00532023#32) (wh0 0).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x00532023#32, 0x80400004#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_0_true_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400000#64 true) 0x80400004#64) rs)
    (ixAt 0x00532023#32) (wh0 0).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x00532023#32, 0x80400004#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd0_1_false (la : LAns) : (wkX mpText la (rep (pinAt 0 0x80400004#64 false)) ixNone [] cyHead).map
    (sumH (pinAt 0 0x80400004#64 false)) = some (true, tm0 1 la, wh0 1, ixAt 0x0110000f#32, la, 0x80400008#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_1_false_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400004#64 false) 0x80400008#64) rs)
    (ixAt 0x0110000f#32) (wh0 1).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0110000f#32, 0x80400008#64, mipv false) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_1_false_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400004#64 false) 0x80400008#64) rs)
    (ixAt 0x0110000f#32) (wh0 1).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0110000f#32, 0x80400008#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd0_1_true (la : LAns) : (wkX mpText la (rep (pinAt 0 0x80400004#64 true)) ixNone [] cyHead).map
    (sumH (pinAt 0 0x80400004#64 true)) = some (true, tm0 1 la, wh0 1, ixAt 0x0110000f#32, la, 0x80400008#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_1_true_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400004#64 true) 0x80400008#64) rs)
    (ixAt 0x0110000f#32) (wh0 1).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0110000f#32, 0x80400008#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_1_true_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400004#64 true) 0x80400008#64) rs)
    (ixAt 0x0110000f#32) (wh0 1).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0110000f#32, 0x80400008#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd0_2_false (la : LAns) : (wkX mpText la (rep (pinAt 0 0x80400008#64 false)) ixNone [] cyHead).map
    (sumH (pinAt 0 0x80400008#64 false)) = some (true, tm0 2 la, wh0 2, ixAt 0x0053a023#32, la, 0x8040000c#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_2_false_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400008#64 false) 0x8040000c#64) rs)
    (ixAt 0x0053a023#32) (wh0 2).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0053a023#32, 0x8040000c#64, mipv false) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_2_false_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400008#64 false) 0x8040000c#64) rs)
    (ixAt 0x0053a023#32) (wh0 2).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0053a023#32, 0x8040000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd0_2_true (la : LAns) : (wkX mpText la (rep (pinAt 0 0x80400008#64 true)) ixNone [] cyHead).map
    (sumH (pinAt 0 0x80400008#64 true)) = some (true, tm0 2 la, wh0 2, ixAt 0x0053a023#32, la, 0x8040000c#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_2_true_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400008#64 true) 0x8040000c#64) rs)
    (ixAt 0x0053a023#32) (wh0 2).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0053a023#32, 0x8040000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_2_true_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x80400008#64 true) 0x8040000c#64) rs)
    (ixAt 0x0053a023#32) (wh0 2).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0053a023#32, 0x8040000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd0_3_false (la : LAns) : (wkX mpText la (rep (pinAt 0 0x8040000c#64 false)) ixNone [] cyHead).map
    (sumH (pinAt 0 0x8040000c#64 false)) = some (true, tm0 3 la, wh0 3, ixAt 0x0000006f#32, la, 0x8040000c#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_3_false_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x8040000c#64 false) 0x8040000c#64) rs)
    (ixAt 0x0000006f#32) (wh0 3).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0000006f#32, 0x8040000c#64, mipv false) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_3_false_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x8040000c#64 false) 0x8040000c#64) rs)
    (ixAt 0x0000006f#32) (wh0 3).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0000006f#32, 0x8040000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd0_3_true (la : LAns) : (wkX mpText la (rep (pinAt 0 0x8040000c#64 true)) ixNone [] cyHead).map
    (sumH (pinAt 0 0x8040000c#64 true)) = some (true, tm0 3 la, wh0 3, ixAt 0x0000006f#32, la, 0x8040000c#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_3_true_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x8040000c#64 true) 0x8040000c#64) rs)
    (ixAt 0x0000006f#32) (wh0 3).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0000006f#32, 0x8040000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl0_3_true_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 0 0x8040000c#64 true) 0x8040000c#64) rs)
    (ixAt 0x0000006f#32) (wh0 3).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0000006f#32, 0x8040000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd1_0_false (la : LAns) : (wkX mpText la (rep (pinAt 1 0x80410000#64 false)) ixNone [] cyHead).map
    (sumH (pinAt 1 0x80410000#64 false)) = some (true, tm1 0 la, wh1 0, ixAt 0x00032283#32, la.tl, 0x80410004#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_0_false_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410000#64 false) 0x80410004#64) rs)
    (ixAt 0x00032283#32) (wh1 0).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x00032283#32, 0x80410004#64, mipv false) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_0_false_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410000#64 false) 0x80410004#64) rs)
    (ixAt 0x00032283#32) (wh1 0).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x00032283#32, 0x80410004#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd1_0_true (la : LAns) : (wkX mpText la (rep (pinAt 1 0x80410000#64 true)) ixNone [] cyHead).map
    (sumH (pinAt 1 0x80410000#64 true)) = some (true, tm1 0 la, wh1 0, ixAt 0x00032283#32, la.tl, 0x80410004#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_0_true_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410000#64 true) 0x80410004#64) rs)
    (ixAt 0x00032283#32) (wh1 0).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x00032283#32, 0x80410004#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_0_true_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410000#64 true) 0x80410004#64) rs)
    (ixAt 0x00032283#32) (wh1 0).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x00032283#32, 0x80410004#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd1_1_false (la : LAns) : (wkX mpText la (rep (pinAt 1 0x80410004#64 false)) ixNone [] cyHead).map
    (sumH (pinAt 1 0x80410004#64 false)) = some (true, tm1 1 la, wh1 1, ixAt 0x0230000f#32, la, 0x80410008#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_1_false_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410004#64 false) 0x80410008#64) rs)
    (ixAt 0x0230000f#32) (wh1 1).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0230000f#32, 0x80410008#64, mipv false) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_1_false_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410004#64 false) 0x80410008#64) rs)
    (ixAt 0x0230000f#32) (wh1 1).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0230000f#32, 0x80410008#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd1_1_true (la : LAns) : (wkX mpText la (rep (pinAt 1 0x80410004#64 true)) ixNone [] cyHead).map
    (sumH (pinAt 1 0x80410004#64 true)) = some (true, tm1 1 la, wh1 1, ixAt 0x0230000f#32, la, 0x80410008#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_1_true_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410004#64 true) 0x80410008#64) rs)
    (ixAt 0x0230000f#32) (wh1 1).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0230000f#32, 0x80410008#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_1_true_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410004#64 true) 0x80410008#64) rs)
    (ixAt 0x0230000f#32) (wh1 1).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0230000f#32, 0x80410008#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd1_2_false (la : LAns) : (wkX mpText la (rep (pinAt 1 0x80410008#64 false)) ixNone [] cyHead).map
    (sumH (pinAt 1 0x80410008#64 false)) = some (true, tm1 2 la, wh1 2, ixAt 0x00042383#32, la.tl, 0x8041000c#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_2_false_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410008#64 false) 0x8041000c#64) rs)
    (ixAt 0x00042383#32) (wh1 2).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x00042383#32, 0x8041000c#64, mipv false) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_2_false_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410008#64 false) 0x8041000c#64) rs)
    (ixAt 0x00042383#32) (wh1 2).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x00042383#32, 0x8041000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd1_2_true (la : LAns) : (wkX mpText la (rep (pinAt 1 0x80410008#64 true)) ixNone [] cyHead).map
    (sumH (pinAt 1 0x80410008#64 true)) = some (true, tm1 2 la, wh1 2, ixAt 0x00042383#32, la.tl, 0x8041000c#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_2_true_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410008#64 true) 0x8041000c#64) rs)
    (ixAt 0x00042383#32) (wh1 2).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x00042383#32, 0x8041000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_2_true_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x80410008#64 true) 0x8041000c#64) rs)
    (ixAt 0x00042383#32) (wh1 2).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x00042383#32, 0x8041000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd1_3_false (la : LAns) : (wkX mpText la (rep (pinAt 1 0x8041000c#64 false)) ixNone [] cyHead).map
    (sumH (pinAt 1 0x8041000c#64 false)) = some (true, tm1 3 la, wh1 3, ixAt 0x0000006f#32, la, 0x8041000c#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_3_false_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x8041000c#64 false) 0x8041000c#64) rs)
    (ixAt 0x0000006f#32) (wh1 3).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0000006f#32, 0x8041000c#64, mipv false) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_3_false_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x8041000c#64 false) 0x8041000c#64) rs)
    (ixAt 0x0000006f#32) (wh1 3).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0000006f#32, 0x8041000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem hd1_3_true (la : LAns) : (wkX mpText la (rep (pinAt 1 0x8041000c#64 true)) ixNone [] cyHead).map
    (sumH (pinAt 1 0x8041000c#64 true)) = some (true, tm1 3 la, wh1 3, ixAt 0x0000006f#32, la, 0x8041000c#64, true, true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_3_true_false (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x8041000c#64 true) 0x8041000c#64) rs)
    (ixAt 0x0000006f#32) (wh1 3).reverse (cyTail true false)).map sumT =
    some (tickTm false, [.PC, .minstret] ++ tickW false, ixAt 0x0000006f#32, 0x8041000c#64, mipv true) := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem tl1_3_true_true (la : LAns) (rs : RegFile) : (wkX mpText la (pf (tailPin (pinAt 1 0x8041000c#64 true) 0x8041000c#64) rs)
    (ixAt 0x0000006f#32) (wh1 3).reverse (cyTail true true)).map sumT =
    some (tickTm true, [.PC, .minstret] ++ tickW true, ixAt 0x0000006f#32, 0x8041000c#64, mipv true) := by
  kernel_rfl

end Weak.Prom.SailS0
