/-
Weak/Prom: **S-2, THE LEAF RULES over Sail** (plan `S2_plan.md` rev 3, P3: "Leaf rules lw/ld, sw/sd, fence, beq/bne,
jal, addi from `wp_walk` + `KStep`").  Each rule is a generic shape of SailLRules.lean (`wp_Kst`, `wp_Kld`, `wp_Kq`)
at a class lemma of S-1 (SailKSt/SailKSd `sw_class`/`sd_class`, SailKLd `lw_k`/`ld_class`, SailKFence `fence_*`,
SailKJal `jal_class`, SailKBr `beq_*`/`bne_*`, SailKAlu `addi_class`).  Premises: the class lemma's own, `KPre`
(+ `KAddr` for loads and stores), and a clean boundary; the obligation (memory classes only) is `R` of the new memory
entry.  Rules are symbolic in the registers (`rd rs1 rs2 : BitVec 5`, plan: no 32-way split).
No `sorry`, no axiom, no `native_decide` (the class lemmas carry counted `bv_decide` certificates, [OWN.P25]).
-/
import Weak.Prom.SailLRules
import Weak.Prom.SailKSt
import Weak.Prom.SailKSd
import Weak.Prom.SailKFence
import Weak.Prom.SailKJal
import Weak.Prom.SailKLd
import Weak.Prom.SailKBr
import Weak.Prom.SailKAlu

namespace Weak.Prom.SailL

open MachCSL MachCSL.Stdpp Iris.Std
open LeanRV64D
open Weak (Image Dsrc paZ dsrcOfNum dsrcsOfNums)
open Weak.Prom
open Weak.Prom.PF (Trace)
open Weak.Prom.HL (bndClean)
open Weak.Prom.SailS0 (Tm LAns fetchTm wordOf)
open Weak.Prom.SailS0b (ixL lwEnc wrX)
open Weak.Prom.SailK (KStep KPre KAddr sEnc lEnc memA stTm stBytes ldTm ldVal fenceEnc fset fenceTm jEnc jTgt
  jalTm bEnc bTgt brTm brCond aEnc aluTm aluVal sw_class sd_class lw_k ld_class fence_ww fence_r_rw fence_rw_rw
  fence_r_r jal_class beq_t beq_n bne_t bne_n addi_class)
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode
open PLabel

section leaf

variable {hlc : HasLC} {GF : BundledGFunctors} [GhostVarG GF HSt] [InvGS_gen hlc GF]
variable {cpu : CPU} {γ : GName} {w : HW} {F : Image} {R : Trace → Prop}
variable {mt : Bool} {f : RegFile} {ix : Ix} {ws : PState} {τ : Trace}

/-- The plain store label of `s{w,d} rs2, imm(rs1)` at `f`. -/
abbrev stLab (f : RegFile) (n : Nat) (imm : BitVec 12) (rs2 rs1 : BitVec 5) : PLabel :=
  LStore false false (paZ (memA f imm rs1)) (stBytes n (uxaXget f rs2)) (dsrcOfNum rs1.toNat)
    (dsrcOfNum rs2.toNat)

/-- **`sw rs2, imm(rs1)`** (C2 `sw_class`). -/
theorem wp_sw {imm : BitVec 12} {rs2 rs1 : BitVec 5} (hc : bndClean ix) (hp : KPre F mt f (sEnc 2#3 imm rs2 rs1))
    (ha : KAddr (memA f imm rs1) 4)
    (hob : ∀ tvs vf ts, StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 4 (uxaXget f rs2))
      (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts → R (memEvS τ) → R (memEvS τ ++ [(stLab f 4 imm rs2 rs1, some ts)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf ts g tr ws', ⌜StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1))
          (stBytes 4 (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) f (sEnc 2#3 imm rs2 rs1)⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(stLab f 4 imm rs2 rs1, some ts)]⌝ -∗
        ⌜ws' = (qWs (stPost (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 4 (uxaXget f rs2)).length
          (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts) (tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL (sEnc 2#3 imm rs2 rs1)⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kst hc (fun tick la => sw_class F mt tick la f imm rs2 rs1 hp ha) hob

/-- **`sd rs2, imm(rs1)`** (C2 `sd_class`). -/
theorem wp_sd {imm : BitVec 12} {rs2 rs1 : BitVec 5} (hc : bndClean ix) (hp : KPre F mt f (sEnc 3#3 imm rs2 rs1))
    (ha : KAddr (memA f imm rs1) 8)
    (hob : ∀ tvs vf ts, StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 8 (uxaXget f rs2))
      (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts → R (memEvS τ) → R (memEvS τ ++ [(stLab f 8 imm rs2 rs1, some ts)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf ts g tr ws', ⌜StOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1))
          (stBytes 8 (uxaXget f rs2)) (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) f (sEnc 3#3 imm rs2 rs1)⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(stLab f 8 imm rs2 rs1, some ts)]⌝ -∗
        ⌜ws' = (qWs (stPost (fr ws (paZ (f .PC)) tvs vf) (paZ (memA f imm rs1)) (stBytes 8 (uxaXget f rs2)).length
          (dsrcOfNum rs1.toNat) (dsrcOfNum rs2.toNat) ts) (tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL (sEnc 3#3 imm rs2 rs1)⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kst hc (fun tick la => sd_class F mt tick la f imm rs2 rs1 hp ha) hob

/-- A load's register write (`LRegW rd [DLdRes, rs1]` unless `rd = x0`). -/
def ldW (rs1 rd : BitVec 5) : List PLabel := if rd = 0 then [] else [LRegW rd.toNat (.DLdRes :: dsrcOfNum rs1.toNat)]

theorem ldW_qdet (rs1 rd : BitVec 5) : ∀ l ∈ ldW rs1 rd, qdet l = true := by
  unfold ldW; split <;> simp [qdet]

theorem ldTm_eq (pc a : BitVec 64) (wd : BitVec 32) (n : Nat) (rs1 rd : BitVec 5) (la : LAns) :
    ldTm pc a wd n rs1 rd la = [fetchTm (paZ pc) wd, .lab (LCtrl []),
      .rd n (wordOf (la 0) n) (fun tvs => LLoad false false (paZ a) tvs (dsrcOfNum rs1.toNat))] ++
      (ldW rs1 rd).map Tm.lab := by
  unfold ldTm ldW; split <;> rfl

/-- The plain load label of `l{w,d} rd, imm(rs1)` at `f` answered by `ltvs`. -/
abbrev ldLab (f : RegFile) (imm : BitVec 12) (rs1 : BitVec 5) (ltvs : List (Nat × BitVec 8)) : PLabel :=
  LLoad false false (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs (dsrcOfNum rs1.toNat)

/-- **`lw rd, imm(rs1)`** (C1 `lw_k`): `rd` gets the sign-extended word of the answer. -/
theorem wp_lw {imm : BitVec 12} {rs1 rd : BitVec 5} (hc : bndClean ix) (hp : KPre F mt f (lwEnc imm rs1 rd))
    (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 4)
    (hob : ∀ tvs vf ltvs vi, ltvs.length = 4 → LdOk w (fr ws (paZ (f .PC)) tvs vf)
      (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs (dsrcOfNum rs1.toNat) vi → R (memEvS τ) →
      R (memEvS τ ++ [(ldLab f imm rs1 ltvs, none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick (la : LAns) tvs vf ltvs vi g tr ws', ⌜answers 4 (wordOf (la 0) 4) ltvs⌝ -∗
        ⌜LdOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (ldVal true 4 (la 0))) (lwEnc imm rs1 rd)⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(ldLab f imm rs1 ltvs, none)]⌝ -∗
        ⌜ws' = (qWs (ldPost (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi) (ldW rs1 rd ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL (lwEnc imm rs1 rd)⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kld hc (fun tick la => by rw [← ldTm_eq]; exact lw_k F mt tick la f imm rs1 rd hp ha) (ldW_qdet rs1 rd) hob

/-- **`ld rd, imm(rs1)`** (C1 `ld_class`). -/
theorem wp_ld {imm : BitVec 12} {rs1 rd : BitVec 5} (hc : bndClean ix) (hp : KPre F mt f (lEnc 3#3 imm rs1 rd))
    (ha : KAddr (uxaXget f rs1 + BitVec.signExtend 64 imm) 8)
    (hob : ∀ tvs vf ltvs vi, ltvs.length = 8 → LdOk w (fr ws (paZ (f .PC)) tvs vf)
      (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs (dsrcOfNum rs1.toNat) vi → R (memEvS τ) →
      R (memEvS τ ++ [(ldLab f imm rs1 ltvs, none)])) :
    hartSt γ ws τ ∗ ▷ (∀ tick (la : LAns) tvs vf ltvs vi g tr ws', ⌜answers 8 (wordOf (la 0) 8) ltvs⌝ -∗
        ⌜LdOk w (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi⌝ -∗
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (ldVal true 8 (la 0))) (lEnc 3#3 imm rs1 rd)⌝ -∗
        ⌜memEvS tr = memEvS τ ++ [(ldLab f imm rs1 ltvs, none)]⌝ -∗
        ⌜ws' = (qWs (ldPost (fr ws (paZ (f .PC)) tvs vf) (paZ (uxaXget f rs1 + BitVec.signExtend 64 imm)) ltvs
          (dsrcOfNum rs1.toNat) vi) (ldW rs1 rd ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL (lEnc 3#3 imm rs1 rd)⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kld hc (fun tick la => by rw [← ldTm_eq]; exact ld_class F mt tick la f imm rs1 rd hp ha) (ldW_qdet rs1 rd) hob

/-- **A FENCE** `pr pw, sr sw` from its class lemma (C5: `fence_ww`, `fence_r_rw`, `fence_rw_rw`, `fence_r_r`). -/
theorem wp_fence {wd : BitVec 32} {pr pw sr sw : Bool} (hc : bndClean ix)
    (hK : ∀ tick la, KStep F mt tick la f wd (fenceTm (f .PC) wd pr pw sr sw) (f .PC + 4) f) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (f .PC + 4) f wd⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) ([LCtrl [], LFence pr pw sr sw] ++ tickL tick))⌝ -∗
          hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL wd⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc hK (by simp [qdet])

/-- **`jal x0, off`** (C7 `jal_class`; `j .` is `off = 0`). -/
theorem wp_jal {off : BitVec 20} (hc : bndClean ix) (hp : KPre F mt f (jEnc off)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws', ⌜KEnd mt tick g (jTgt (f .PC) off) f (jEnc off)⌝ -∗ ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) ([LCtrl [], LCtrl []] ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL (jEnc off)⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => jal_class F mt tick la f off hp) (by simp [qdet])

/-- A branch's control labels. -/
def brL (rs1 rs2 : BitVec 5) (taken : Bool) : List PLabel :=
  LCtrl (dsrcsOfNums [rs1.toNat, rs2.toNat]) :: (if taken then [LCtrl (dsrcsOfNums [rs1.toNat, rs2.toNat])] else [])

theorem brTm_eq (pc : BitVec 64) (wd : BitVec 32) (rs1 rs2 : BitVec 5) (taken : Bool) :
    brTm pc wd rs1 rs2 taken = fetchTm (paZ pc) wd :: (brL rs1 rs2 taken).map Tm.lab := by
  unfold brTm brL; cases taken <;> rfl

/-- **A BRANCH** from its class lemma (C6: `beq_t`/`beq_n`/`bne_t`/`bne_n`, …), taken or not. -/
theorem wp_br {f3 : BitVec 3} {off : BitVec 12} {rs2 rs1 : BitVec 5} {taken : Bool} (hc : bndClean ix)
    (hK : ∀ tick la, SailK.KBr F mt tick la f f3 off rs2 rs1 taken) (hp : KPre F mt f (bEnc f3 off rs2 rs1)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws',
        ⌜KEnd mt tick g (if taken then bTgt (f .PC) off else f .PC + 4) f (bEnc f3 off rs2 rs1)⌝ -∗
        ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf) (brL rs1 rs2 taken ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL (bEnc f3 off rs2 rs1)⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => by rw [← brTm_eq]; exact hK tick la hp)
    (by intro l hl; unfold brL at hl; split at hl <;> simp at hl <;> rcases hl with rfl | rfl <;> rfl)

/-- An ALU instruction's labels (`LCtrl []`, `LRegW rd srcs` unless `rd = x0`). -/
def aluL (rd : BitVec 5) (srcs : List Dsrc) : List PLabel := LCtrl [] :: (if rd = 0 then [] else [LRegW rd.toNat srcs])

theorem aluTm_eq (pc : BitVec 64) (wd : BitVec 32) (rd : BitVec 5) (srcs : List Dsrc) :
    aluTm pc wd rd srcs = fetchTm (paZ pc) wd :: (aluL rd srcs).map Tm.lab := by
  unfold aluTm aluL; split <;> rfl

/-- **`addi rd, rs1, imm`** (C3 `addi_class`; `nop`, `li`). -/
theorem wp_addi {imm : BitVec 12} {rs1 rd : BitVec 5} (hc : bndClean ix) (hp : KPre F mt f (aEnc 0#3 imm rs1 rd)) :
    hartSt γ ws τ ∗ ▷ (∀ tick tvs vf g tr ws',
        ⌜KEnd mt tick g (f .PC + 4) (wrX f rd (aluVal .add (uxaXget f rs1) (BitVec.signExtend 64 imm)))
          (aEnc 0#3 imm rs1 rd)⌝ -∗
        ⌜memEvS tr = memEvS τ⌝ -∗
        ⌜ws' = (qWs (fpost (qpost ws LInstr) (paZ (f .PC)) tvs vf)
          (aluL rd (dsrcsOfNums [rs1.toNat]) ++ tickL tick))⌝ -∗ hartSt γ ws' tr -∗
        wpH γ w (ΨR F R) ⟨cpu, .pure (), g, none, ixL (aEnc 0#3 imm rs1 rd)⟩)
      ⊢ wpH (GF := GF) γ w (ΨR F R) ⟨cpu, .pure (), f, none, ix⟩ :=
  wp_Kq hc (fun tick la => by rw [← aluTm_eq]; exact addi_class F mt tick la f imm rs1 rd hp)
    (by intro l hl; unfold aluL at hl; split at hl <;> simp at hl <;> rcases hl with rfl | rfl <;> rfl)

end leaf

end Weak.Prom.SailL
