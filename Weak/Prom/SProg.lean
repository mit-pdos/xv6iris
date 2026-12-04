/-
Weak/Prom: **THE PROGRAM** (plan of record rev 2, series U, §1.1 `SProg`; spike U0.3, change `rpqurzxlnyxl`,
`SpikeU03.lean` §1-§2; spike finding F-6 of U0.4).

* `SProg`: per hart its text as the MODEL'S OWN instructions (`LeanRV64D.instruction`), its initial GPRs, the
  initial bytes.  Every address is a physical RAM address, as the program states it.  Hart `h`'s code is its text followed by
  the end idiom `j .` (`jSelf`), at `codeBase h = 0x80400000 + 0x10000·h`, at most `maxCode` words.
* `img`: the text's bytes (the encoder `enc`, SEnc.lean, little-endian), else the initial bytes, else 0 (TOTAL);
  `text`: the code ranges; `txt := textOf img text` (the fetch guard of the logic and of `NoErrF`).
* `file c`: the platform's power-on file (`MachCSL.bootLand c Vtest.zeroRegs`, Lang.lean:373), every GPR from the
  program (absent: 0, herd's convention), `PC := codeBase c`; NO `pf` overwrite: the pins are a THEOREM,
  `file_agree`, for all eight CPUs (one kernel evaluation of the boot program per CPU, the spike's route).
* `start`: the harts at their boundaries (`hartInit`).  `wf`: at most `NCPU` harts, code within `maxCode`, every
  instruction encodable, data below the code.
* The generic facts the kit and the rows use: `img_word` (the image holds `enc` of instruction `k` at
  `codeBase h + 4k`), `text_iff`, `text_data`, `img_mem`, `img_total`, `file_agree`, `file_pc`, `file_gpr`,
  `file_mtvec`, `start_get`, `start_atBoundary`, `kpreP` (the kit's `KPre` at an instruction of the program), and
  the tactic `prog_wf` (kernel `decide`, which evaluates `enc` on the program's instructions: decisions Rev 3
  delta 1 allow it where cheap).
No `sorry`, no axiom, no `native_decide`.
-/
import Weak.Prom.SEnc
import Weak.Prom.SailKKit
import Weak.Prom.SailLAdeq

namespace Weak.Prom.Prog

open MachCSL LeanRV64D LeanRV64D.Functions
open Weak (Image paZ)
open Weak.Prom Weak.Prom.SailS0 Weak.Prom.SailS0b

/-! ## 1. Layout and the program -/

/-- Hart `h`'s code base (a physical RAM address). -/
def codeBase (h : Nat) : Nat := 0x80400000 + 0x10000 * h
/-- The most words of a hart's code (the end idiom included): `4·maxCode = 0x10000`, the spacing of the bases. -/
def maxCode : Nat := 0x4000

/-- **THE PROGRAM**: per hart its text (the model's own instructions), initial GPRs, initial bytes. -/
structure SProg where
  harts : List (List instruction)
  regs : List (List (BitVec 5 × BitVec 64)) := []
  mem : List (Nat × BitVec 8) := []

namespace SProg

/-- Hart `h`'s text (empty outside the harts). -/
def prog (P : SProg) (h : Nat) : List instruction := (P.harts[h]?).getD []
/-- THE END IDIOM `j .` (`jal x0, 0`). -/
def jSelf : instruction := .JAL (0#21, .Regidx 0#5)
/-- Hart `h`'s code: its text, then `j .`. -/
def code (P : SProg) (h : Nat) : List instruction := P.prog h ++ [jSelf]
/-- The address of hart `h`'s `j .`. -/
def endPC (P : SProg) (h : Nat) : Nat := codeBase h + 4 * (P.prog h).length
/-- Hart `h`'s words (an unencodable instruction is word 0, an illegal instruction; `wf` rules it out). -/
def words (P : SProg) (h : Nat) : List (BitVec 32) := (P.code h).map (fun i => (enc i).getD 0)
/-- The text byte at `a`: in hart `h`'s code range, byte `o % 4` of its word `o / 4` (`o` the offset). -/
def textByte (P : SProg) (a : Int) : Option (BitVec 8) :=
  if (codeBase 0 : Int) ≤ a then
    let h := (a - codeBase 0).toNat / 0x10000
    let o := (a - codeBase 0).toNat % 0x10000
    if h < P.harts.length ∧ o < 4 * (P.code h).length then
      some (((P.words h).getD (o / 4) 0).extractLsb' (8 * (o % 4)) 8)
    else none
  else none
/-- THE TEXT RANGE. -/
def text (P : SProg) (a : Int) : Bool := (P.textByte a).isSome
/-- The initial byte at `a` (the first entry for `a`; 0 if none). -/
def memByte (P : SProg) (a : Int) : BitVec 8 := ((P.mem.find? (fun p => decide ((p.1 : Int) = a))).map (·.2)).getD 0
/-- **THE IMAGE**: the text, else the initial bytes, else 0. -/
def img (P : SProg) : Image := fun a => some ((P.textByte a).getD (P.memByte a))
/-- **THE TEXT IMAGE** (the fetch guard: `SailLAdeq.guarded`, `NoErrF`). -/
def txt (P : SProg) : Image := SailL.textOf P.img P.text
/-- Hart `h`'s initial GPR `r` (`x0` and absent registers: 0). -/
def gpr (P : SProg) (h : Nat) (r : BitVec 5) : BitVec 64 :=
  if r = 0 then 0 else (((P.regs[h]?).getD []).lookup r).getD 0
/-- **THE START FILE** of CPU `c`: the platform's power-on file, every GPR from the program, `PC := codeBase c`. -/
def file (P : SProg) (c : CPU) : RegFile :=
  ((List.range 31).foldl (fun f k => wrX f (BitVec.ofNat 5 (k + 1)) (P.gpr c.val (BitVec.ofNat 5 (k + 1))))
    (bootLand c Vtest.zeroRegs)).set .PC (BitVec.ofNat 64 (codeBase c.val))
/-- **THE HARTS**, at their boundaries. -/
def start (P : SProg) : List HState :=
  ((List.finRange NCPU).take P.harts.length).map (fun c => hartInit c (P.file c))

/-- A well-formed program. -/
structure wf (P : SProg) : Prop where
  harts : P.harts.length ≤ NCPU
  size : ∀ h, (P.code h).length ≤ maxCode
  enc : ∀ h, ∀ i ∈ P.code h, (Prog.enc i).isSome
  data : ∀ p ∈ P.mem, 0x80000000 ≤ p.1 ∧ p.1 < codeBase 0

end SProg

open SProg

/-! ## 2. The image -/

theorem enc_jSelf' : enc SProg.jSelf = some 0x6f#32 := enc_jSelf

/-- The text byte at offset `o` of hart `h`'s code. -/
theorem textByte_code {P : SProg} (hP : P.wf) {h : Nat} (hh : h < P.harts.length) (o : Nat)
    (ho : o < 4 * (P.code h).length) :
    P.textByte ((codeBase h + o : Nat) : Int) = some (((P.words h).getD (o / 4) 0).extractLsb' (8 * (o % 4)) 8) := by
  have hs := hP.size h
  have e : ((codeBase h + o : Nat) : Int) - ((codeBase 0 : Nat) : Int) = ((0x10000 * h + o : Nat) : Int) := by
    simp only [codeBase]; omega
  have e1 : (0x10000 * h + o) / 0x10000 = h := by simp only [maxCode] at hs; omega
  have e2 : (0x10000 * h + o) % 0x10000 = o := by simp only [maxCode] at hs; omega
  simp only [textByte, e, Int.toNat_natCast, e1, e2]
  rw [if_pos (by simp only [codeBase]; omega), if_pos ⟨hh, ho⟩]

/-- Bytes to a word: the converse of `nthByte_imgWord`. -/
theorem imgWord_of_bytes (F : Image) (a : Int) (f : Nat → BitVec 8) :
    ∀ n : Nat, (∀ j : Nat, j < n → F (a + (j : Int)) = some (f j)) → imgWord F a n = some (wordOf f n)
  | 0, _ => rfl
  | n + 1, h => by
    simp only [imgWord, wordOf, imgWord_of_bytes F a f n (fun j hj => h j (by omega)), h n (by omega)]

/-- **`img_word`** (plan §1.1 G1): the image holds `enc` of instruction `k` of hart `h` at `codeBase h + 4k`. -/
theorem img_word {P : SProg} (hP : P.wf) {h k : Nat} {i : instruction} (hh : h < P.harts.length)
    (hk : (P.code h)[k]? = some i) : imgWord P.img ((codeBase h + 4 * k : Nat) : Int) 4 = enc i := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hP.enc h i (List.mem_of_getElem? hk))
  have hkl : k < (P.code h).length := (List.getElem?_eq_some_iff.1 hk).1
  have hwk : (P.words h).getD k 0 = w := by simp [words, hk, hw]
  rw [hw, ← wordOf_nthByte (n := 4) w]
  refine imgWord_of_bytes _ _ _ 4 (fun j hj => ?_)
  have ea : ((codeBase h + 4 * k : Nat) : Int) + (j : Int) = ((codeBase h + (4 * k + j) : Nat) : Int) := by omega
  have e1 : (4 * k + j) / 4 = k := by omega
  have e2 : (4 * k + j) % 4 = j := by omega
  simp only [img, ea, textByte_code hP hh (4 * k + j) (by omega), e1, e2, hwk, Option.getD_some, nthByte]

/-- **`text_iff`** (G2): the text range is the code ranges. -/
theorem text_iff {P : SProg} (hP : P.wf) (a : Int) :
    P.text a = true ↔ ∃ h < P.harts.length, (codeBase h : Int) ≤ a ∧ a < codeBase h + 4 * (P.code h).length := by
  constructor
  · intro ht
    simp only [text, textByte] at ht
    by_cases h0 : ((codeBase 0 : Nat) : Int) ≤ a
    · rw [if_pos h0] at ht
      generalize hn : (a - ((codeBase 0 : Nat) : Int)).toNat = n at ht
      have hn' : (n : Int) = a - ((codeBase 0 : Nat) : Int) := by rw [← hn]; exact Int.toNat_of_nonneg (by omega)
      by_cases hc : n / 0x10000 < P.harts.length ∧ n % 0x10000 < 4 * (P.code (n / 0x10000)).length
      · refine ⟨n / 0x10000, hc.1, ?_, ?_⟩ <;> simp only [codeBase] at hn' ⊢ <;> omega
      · rw [if_neg hc] at ht; cases ht
    · rw [if_neg h0] at ht; cases ht
  · rintro ⟨h, hh, h1, h2⟩
    have := textByte_code hP hh (a - codeBase h).toNat (by omega)
    rw [show ((codeBase h + (a - codeBase h).toNat : Nat) : Int) = a by omega] at this
    simp [text, this]

/-- **`text_data`** (G2): below the code there is no text. -/
theorem text_data (P : SProg) {a : Int} (ha : a < codeBase 0) : P.text a = false := by
  simp only [text, textByte]; rw [if_neg (by omega)]; rfl

/-- **`img_mem`** (G3): outside the text the image is the initial bytes. -/
theorem img_mem (P : SProg) {a : Int} (ha : P.text a = false) : P.img a = some (P.memByte a) := by
  simp only [text, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ha
  simp [img, ha]

/-- The image is total (spike finding F-6). -/
theorem img_total (P : SProg) (a : Int) : (P.img a).isSome := rfl

/-! ## 3. The start file -/

/-- The 20 pinned registers of `mPin false` and `mtvec`. -/
def pinT (f : RegFile) :=
  (f .cur_privilege, f .mcountinhibit, f .minstretcfg, f .mcyclecfg, f .hart_state, f .misa, f .mideleg, f .sig_meip,
   f .sig_seip, f .mie, f .mstatus, f .pma_regions, f .pmpcfg_n, f .pmpaddr_n, f .htif_tohost_base, f .elp,
   f .mseccfg, f .mtimecmp, f .menvcfg, f .mip, f .mtvec)

/-- Their values: the pins (`cfgPin`, `mipv false`) and the power-on `mtvec`. -/
def pinV := pinT ((rep (mPin false)).set .mtvec 0#64)

/-! **THE POWER-ON FILE, EVERY CPU**: one kernel evaluation of the boot program per CPU. -/
theorem boot_pinT0 : pinT (bootLand ⟨0, by decide⟩ Vtest.zeroRegs) = pinV := by kernel_rfl
theorem boot_pinT1 : pinT (bootLand ⟨1, by decide⟩ Vtest.zeroRegs) = pinV := by kernel_rfl
theorem boot_pinT2 : pinT (bootLand ⟨2, by decide⟩ Vtest.zeroRegs) = pinV := by kernel_rfl
theorem boot_pinT3 : pinT (bootLand ⟨3, by decide⟩ Vtest.zeroRegs) = pinV := by kernel_rfl
theorem boot_pinT4 : pinT (bootLand ⟨4, by decide⟩ Vtest.zeroRegs) = pinV := by kernel_rfl
theorem boot_pinT5 : pinT (bootLand ⟨5, by decide⟩ Vtest.zeroRegs) = pinV := by kernel_rfl
theorem boot_pinT6 : pinT (bootLand ⟨6, by decide⟩ Vtest.zeroRegs) = pinV := by kernel_rfl
theorem boot_pinT7 : pinT (bootLand ⟨7, by decide⟩ Vtest.zeroRegs) = pinV := by kernel_rfl

theorem boot_pinT (c : CPU) : pinT (bootLand c Vtest.zeroRegs) = pinV := by
  obtain ⟨n, hn⟩ := c
  have h8 : n < 8 := hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boot_pinT0
  · exact boot_pinT1
  · exact boot_pinT2
  · exact boot_pinT3
  · exact boot_pinT4
  · exact boot_pinT5
  · exact boot_pinT6
  · exact boot_pinT7

/-- The pins hold of every file with the pinned values. -/
theorem agree_of_pinT {f : RegFile} (h : pinT f = pinV) : agree (mPin false) f := by
  simp only [pinT, pinV, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, -⟩ := h
  intro r v hv
  by_cases hm : r = .mip
  · subst hm
    simp only [mPin, RegPin.set_same', Option.some.injEq] at hv
    subst hv; exact h20.trans rfl
  rw [SailK.mPin_other _ _ hm] at hv
  unfold cfgPin at hv
  split at hv <;> (try cases hv) <;>
    first
    | exact h1.trans rfl | exact h2.trans rfl | exact h3.trans rfl | exact h4.trans rfl | exact h5.trans rfl
    | exact h6.trans rfl | exact h7.trans rfl | exact h8.trans rfl | exact h9.trans rfl | exact h10.trans rfl
    | exact h11.trans rfl | exact h12.trans rfl | exact h13.trans rfl | exact h14.trans rfl | exact h15.trans rfl
    | exact h16.trans rfl | exact h17.trans rfl | exact h18.trans rfl | exact h19.trans rfl

/-- GPR writes keep the pins. -/
theorem agree_wrX {f : RegFile} (h : agree (mPin false) f) (i : BitVec 5) (v : BitVec 64) :
    agree (mPin false) (wrX f i v) := by
  intro r w hr
  have hg : r ∉ uxaGprs := fun hm => by
    have : r ≠ .mip := by rintro rfl; simp [uxaGprs] at hm
    rw [SailK.mPin_other _ _ this, SailK.cfgPin_gpr r hm] at hr; cases hr
  rw [SailK.wrX_other _ _ _ _ hg]; exact h r w hr

theorem agree_foldl {g : Nat → BitVec 5} {v : Nat → BitVec 64} :
    ∀ (l : List Nat) (f : RegFile), agree (mPin false) f →
      agree (mPin false) (l.foldl (fun f k => wrX f (g k) (v k)) f)
  | [], _, h => h
  | _ :: l, _, h => agree_foldl l _ (agree_wrX h _ _)

/-- **`file_agree`** (G4, REQUIRED for all 8 CPUs): the start file agrees with the M-mode pins. -/
theorem file_agree (P : SProg) (c : CPU) : agree (mPin false) (P.file c) := by
  intro r v hr
  have hpc : r ≠ .PC := by rintro rfl; cases hr
  rw [file, RegFile.set_other _ _ _ _ hpc]
  exact agree_foldl _ _ (agree_of_pinT (boot_pinT c)) r v hr

/-- **`file_pc`** (G5). -/
theorem file_pc (P : SProg) (c : CPU) : P.file c .PC = BitVec.ofNat 64 (codeBase c.val) := by
  simp [file]

/-- **`file_gpr`** (G5): the start file's GPRs are the program's (32 closed cases, by the kernel). -/
theorem file_gpr (P : SProg) (c : CPU) (r : BitVec 5) : uxaXget (P.file c) r = P.gpr c.val r := by
  rw [file, uxaXget_set _ _ _ (by decide)]
  obtain ⟨⟨n, hn⟩⟩ := r
  have h32 : n < 32 := hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
      n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨
      n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (show _ = _; kernel_rfl)

/-- The power-on `mtvec` is 0, outside every code range. -/
theorem file_mtvec_eq (P : SProg) (c : CPU) : P.file c .mtvec = 0#64 := by
  have hm := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (boot_pinT c)
  have hw : ∀ (l : List Nat) (f : RegFile),
      (l.foldl (fun f k => wrX f (BitVec.ofNat 5 (k + 1)) (P.gpr c.val (BitVec.ofNat 5 (k + 1)))) f) .mtvec =
        f .mtvec := by
    intro l; induction l with
    | nil => intro f; rfl
    | cons k l ih => intro f; rw [List.foldl_cons, ih]; exact SailK.wrX_other _ _ _ _ (by decide)
  rw [file, RegFile.set_other _ _ _ _ (by decide), hw]
  exact hm

/-- **`file_mtvec`**: the trap vector is in no hart's code range. -/
theorem file_mtvec (P : SProg) (c : CPU) :
    ∀ h, ¬ (codeBase h ≤ (P.file c .mtvec).toNat ∧ (P.file c .mtvec).toNat < codeBase h + 4 * maxCode) := by
  intro h ⟨h1, _⟩; rw [file_mtvec_eq] at h1; simp [codeBase] at h1

/-- **`start_get`** (G6). -/
theorem start_get {P : SProg} {h : Nat} {s : HState} (hs : P.start[h]? = some s) :
    h < P.harts.length ∧ ∃ c : CPU, c.val = h ∧ s = hartInit c (P.file c) := by
  unfold start at hs
  rw [List.getElem?_map] at hs
  rcases ht : ((List.finRange NCPU).take P.harts.length)[h]? with _ | c
  · rw [ht] at hs; cases hs
  · rw [ht] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    obtain ⟨hlt, hc⟩ := List.getElem?_eq_some_iff.1 ht
    simp only [List.length_take, List.length_finRange] at hlt
    have hcv : c.val = h := by rw [← hc]; simp
    exact ⟨by omega, c, hcv, rfl⟩

/-- **`text_start`** (item 1): a started hart's program has a text byte (the first byte of its code; `code` ends in
`j .`). -/
theorem text_start {P : SProg} {h : Nat} {s : HState} (hs : P.start[h]? = some s) : ∃ a, P.text a = true := by
  refine ⟨((codeBase h : Nat) : Int), ?_⟩
  have hh := (start_get hs).1
  have hc : 0 < (P.code h).length := by simp [SProg.code]
  have e : ((codeBase h : Nat) : Int) - ((codeBase 0 : Nat) : Int) = ((0x10000 * h : Nat) : Int) := by
    simp only [codeBase]; omega
  have e1 : (0x10000 * h) / 0x10000 = h := by omega
  have e2 : (0x10000 * h) % 0x10000 = 0 := by omega
  simp only [SProg.text, SProg.textByte, e, Int.toNat_natCast, e1, e2]
  rw [if_pos (by simp only [codeBase]; omega), if_pos ⟨hh, by omega⟩]
  rfl

/-- **`start_atBoundary`** (spike finding F-6; `atBoundary s := s.ix = ixNone ∧ s.fn = none`, F-3). -/
theorem start_atBoundary (P : SProg) : ∀ s ∈ P.start, s.ix = ixNone ∧ s.fn = none := by
  intro s hs
  simp only [start, List.mem_map] at hs
  obtain ⟨c, -, rfl⟩ := hs
  exact ⟨rfl, rfl⟩

/-! ## 4. The kit's premise at an instruction of the program -/

/-- **`kpreP`**: the kit's `KPre` at instruction `k` of hart `h` (no kernel evaluation of the encoder). -/
theorem kpreP {P : SProg} (hP : P.wf) {h k : Nat} {i : instruction} {w : BitVec 32} {mt : Bool} {f : RegFile}
    (hh : h < P.harts.length) (hk : (P.code h)[k]? = some i) (he : enc i = some w) (hag : agree (mPin mt) f)
    (hpc : f .PC = BitVec.ofNat 64 (codeBase h + 4 * k)) : SailK.KPre P.img mt f w := by
  have h8 : h < 8 := Nat.lt_of_lt_of_le hh hP.harts
  have hkl : k < (P.code h).length := (List.getElem?_eq_some_iff.1 hk).1
  have hs := hP.size h
  simp only [maxCode] at hs
  have hpcN : (f .PC).toNat = codeBase h + 4 * k := by
    rw [hpc, BitVec.toNat_ofNat]; simp only [codeBase]; omega
  refine ⟨hag, ?_, ?_, ?_, ?_⟩
  · rw [hpcN]; simp only [codeBase]; omega
  · rw [hpcN]; simp only [codeBase]; omega
  · rw [hpcN]; simp only [codeBase]; omega
  · rw [paZ, hpcN, img_word hP hh hk, he]

/-! ## 5. Well-formedness of concrete programs -/

theorem wf_of {P : SProg} (h1 : P.harts.length ≤ NCPU) (h2 : ∀ l ∈ P.harts, l.length < maxCode)
    (h3 : ∀ l ∈ P.harts, ∀ i ∈ l, (enc i).isSome) (h4 : ∀ p ∈ P.mem, 0x80000000 ≤ p.1 ∧ p.1 < codeBase 0) :
    P.wf := by
  have hp : ∀ h, P.prog h = [] ∨ P.prog h ∈ P.harts := by
    intro h; simp only [prog]
    cases e : P.harts[h]? with
    | none => exact Or.inl rfl
    | some l => exact Or.inr (List.mem_of_getElem? e)
  refine ⟨h1, fun h => ?_, fun h i hi => ?_, h4⟩
  · simp only [code, List.length_append, List.length_singleton]
    rcases hp h with e | e
    · rw [e]; simp [maxCode]
    · have := h2 _ e; omega
  · simp only [code, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · rcases hp h with e | e
      · rw [e] at hi; cases hi
      · exact h3 _ e i hi
    · rw [enc_jSelf']; rfl

/-- **`prog_wf`**: a concrete program is well formed (the kernel evaluates `enc` on its instructions). -/
macro "prog_wf" : tactic =>
  `(tactic| exact wf_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

end Weak.Prom.Prog
