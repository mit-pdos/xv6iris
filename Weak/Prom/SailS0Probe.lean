import Weak.Prom.SailS0Walk
import Weak.Prom.MachSail

namespace Weak.Prom.SailS0

open MachCSL MachCSL.Stdpp Iris.Std
open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D
open Weak (Image Dsrc)
open Weak.Prom
open PLabel

def bootF (hid : Nat) : RegFile :=
  ((bootRun (bootProg (BitVec.ofNat 64 hid) bootPMA) Vtest.zeroRegs).map (·.2)).getD Vtest.zeroRegs

def code0 : List Nat := [0x00532023, 0x0110000f, 0x0053a023, 0x0000006f]
def code1 : List Nat := [0x00032283, 0x0230000f, 0x00042383, 0x0000006f]

def textByte (a : Int) : BitVec 8 :=
  let f := fun (b : Int) (ws : List Nat) =>
    if b ≤ a ∧ a < b + 4 * ws.length then
      some (BitVec.ofNat 8 (((ws[((a - b) / 4).toNat]?).getD 0) >>> (8 * ((a - b) % 4).toNat)))
    else none
  match f 0x80400000 code0 with
  | some v => v
  | none => match f 0x80410000 code1 with
    | some v => v
    | none => 0

def mpImg : Image := fun a => some (textByte a)

def rs0 (h : Nat) (pc : Nat) : RegFile :=
  if h = 0 then
    ((((bootF 0).set .PC (BitVec.ofNat 64 pc)).set .x5 1#64).set .x6 0x80001000#64).set .x7 0x80002000#64
  else
    (((bootF 1).set .PC (BitVec.ofNat 64 pc)).set .x6 0x80002000#64).set .x8 0x80001000#64

def showD : Dsrc → String
  | .DReg r => s!"r{r}"
  | .DLdRes => "res"

def showL : PLabel → String
  | LSilent => "silent"
  | LLoad aq rl b _ a => s!"ld {aq} {rl} {b} {a.map showD}"
  | LStore aq rl b d a v => s!"st {aq} {rl} {b} {d} {a.map showD} {v.map showD}"
  | LFence a b c d => s!"fence {a}{b}{c}{d}"
  | LRegW r s => s!"regw {r} {s.map showD}"
  | LCtrl s => s!"ctrl {s.map showD}"
  | LInstr => "instr"
  | LIFetch b _ => s!"fetch {b}"
  | _ => "other"

def showT : Tm → String
  | .lab l => showL l
  | .rd n w mk => s!"rd{n} {w} " ++ showL (mk [])

def go (h pc : Nat) (tick : Bool) : String :=
  match wk mpImg (fun _ _ => 0) (rs0 h pc) ixNone (riscvStepP (fun _ => false) tick) with
  | some (ts, rs, ix, W) => s!"h{h} pc={pc} tick={tick}: {ts.map showT} PC={rs .PC} W={W.map (fun r => r.ctorIdx)} bits={ix.bits} sc={isSC ix.bits} cbo={(cboKind ix.bits).isSome} amocas={isAmocas ix.bits}"
  | none => "FAIL"

#eval [go 0 0x80400000 false, go 0 0x80400004 false, go 0 0x80400008 false, go 0 0x8040000c false,
       go 1 0x80410000 false, go 1 0x80410004 false, go 1 0x80410008 false, go 1 0x8041000c false,
       go 0 0x80400000 true, go 1 0x8041000c true]
#eval [Register.PC.ctorIdx, Register.mip.ctorIdx, Register.mtime.ctorIdx, Register.mcycle.ctorIdx, Register.minstret.ctorIdx,
  Register.nextPC.ctorIdx, Register.minstret_increment.ctorIdx, Register.x5.ctorIdx, Register.x7.ctorIdx]
#eval [Weak.eregNum Register.mcycle, Weak.eregNum Register.mtime, Weak.eregNum Register.minstret, Weak.eregNum Register.mip]

end Weak.Prom.SailS0
namespace Weak.Prom.SailS0
open MachCSL LeanRV64D Weak.Prom Sail Sail.ConcurrencyInterfaceV1

def rdSet (F : Image) : RegFile → SailM Unit → List Register → List Register
  | _, .pure _, acc => acc
  | _, .impure (.error _) _, acc => acc
  | rs, .impure (.ok o) k, acc =>
    match o, k with
    | .regRead r, k => rdSet F rs (k (rs r)) (if acc.contains r then acc else acc ++ [r])
    | .regWrite r v, k => rdSet F (rs.set r v) (k PUnit.unit) acc
    | .memRead n _ req, k =>
      if akIfetch req.access_kind then
        match imgWord F (paZ req.pa) n with
        | some w => rdSet F rs (k (.Ok (w, none))) acc
        | none => acc
      else rdSet F rs (k (.Ok (0, none))) acc
    | .memWrite _ _ _, k => rdSet F rs (k (.Ok (some true))) acc
    | .barrier _, k => rdSet F rs (k ()) acc
    | .instrAnnounce _ _, k => rdSet F rs (k ()) acc
    | .branchAnnounce _ _, k => rdSet F rs (k ()) acc
    | .cacheOp _, k => rdSet F rs (k ()) acc
    | .tlbi _, k => rdSet F rs (k ()) acc
    | .takeException _, k => rdSet F rs (k ()) acc
    | .returnException _, k => rdSet F rs (k ()) acc
    | .translationStart _, k => rdSet F rs (k ()) acc
    | .translationEnd _, k => rdSet F rs (k ()) acc
    | .cycleCount, k => rdSet F rs (k ()) acc
    | .message _, k => rdSet F rs (k ()) acc
    | _, _ => acc

#eval (List.range 8).map fun i =>
  let h := i / 4; let pc := (if h = 0 then 0x80400000 else 0x80410000) + 4 * (i % 4)
  ((rdSet mpImg (rs0 h pc) (riscvStepP (fun _ => false) true) []).map (fun r => s!"{repr r}"))
end Weak.Prom.SailS0
namespace Weak.Prom.SailS0
open MachCSL LeanRV64D Weak.Prom
#eval (List.range 2).map fun h => let f := bootF h
  (s!"priv={repr (f .cur_privilege)} mci={f .mcountinhibit} mirc={f .minstretcfg} mcyc={f .mcyclecfg} hs={repr (f .hart_state)} misa={f .misa} mideleg={f .mideleg} mip={f .mip} meip={f .sig_meip} seip={f .sig_seip} mie={f .mie} mstatus={f .mstatus}",
   s!"pmaEq={f .pma_regions == bootPMA} pmpcfg={(f .pmpcfg_n).toList.all (· == 0)} pmpaddr={(f .pmpaddr_n).toList.all (· == 0)} tohost={f .htif_tohost_base} elp={f .elp} mseccfg={f .mseccfg} mtimecmp={f .mtimecmp} menvcfg={f .menvcfg}")
end Weak.Prom.SailS0
