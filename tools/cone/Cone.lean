/-
tools/cone/Cone.lean — THE CONE of a theorem: every declaration it reaches, with its module, start line and line count.

  lake env lean --run tools/cone/Cone.lean [--full] [--forbid P,Q,…] [--count P] [--quiet] <Module> <Decl> [<Decl> …]

* Default (the STATEMENT cone, mini plan rev 4 §0, K5): every declaration reached from the theorem's TYPE through
  definition bodies and inductive constructors, never through a theorem's proof.  What a reader must vet to trust the
  statement; Lean checks the proofs.
* `--full`: the WHOLE cone — types, definition bodies, theorem PROOFS and `opaque` values too (`ConstantInfo.value?`
  with `allowOpaque`), the walk `tools/audit/Audit.lean` does.  What the theorem's proof rests on.
* `--forbid P,Q,…`: a CHECK.  Every constant of the cone whose name or module has one of the comma-separated prefixes
  (e.g. `LeanRV64D,Sail`) is printed as `FORBIDDEN <module> <name>`, and every `bv_decide` certificate
  (`<decl>._native.bv_decide.ax_*`, the audit's counted family) as `BVDECIDE <name>`; the run then EXITS 1.  This is
  how `tools/ci/cone_weak.sh` checks that the completeness theorem `Weak.Prom.Ref.rvwmo_complete` is Sail-free.
  Generated and internal declarations are checked too (they are skipped only in the per-declaration listing).
* `--count P` (default `Weak`): the declarations under the module prefix `P` are summed in `counted=` and are not
  ALIEN.  (Stage S-2 counted `Weak.Mini`, the minimal stack deleted with the Rocq-era line; see `weak-archive`.)
* `--quiet`: only the `CONE` / `FORBID` summary lines and the `FORBIDDEN` / `BVDECIDE` hits, no listing.

Output, per decl: `CONE <decl> lines=<n> counted=<n> decls=<n> mode=statement|full`, then one
`  <module> <name> <line> <lines>` per (non-generated) declaration, ordered by module, then line.  `ALIEN <module>
<name>` marks a declaration outside the allowlist (the `--count` prefix; Lean core: Init, Lean, Std; iris-lean: Iris;
its lake dependencies: Batteries, Qq) — informational, never a failure.  With `--forbid`, a closing
`FORBID <decl> consts=<n> forbidden=<n> bv_decide=<n> OK|FAIL` line.  A walk that runs out of fuel prints
`TRUNCATED <decl>` and fails (exit 1) in every mode.
-/
import Lean
open Lean Meta

/-- The cone of `roots`: types, definition bodies, inductive constructors; with `full`, also theorem proofs and
`opaque` values.  The second component is `true` iff the walk's fuel ran out with constants still to visit (the
cone is then INCOMPLETE, and `report` fails rather than pass a check over part of it). -/
def coneOf (env : Environment) (roots : List Name) (full : Bool) : NameSet × Bool := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        let mut ns := ci.type.getUsedConstants.toList
        if full then
          if let some v := ci.value? (allowOpaque := true) then ns := ns ++ v.getUsedConstants.toList
        else if let .defnInfo d := ci then
          ns := ns ++ d.value.getUsedConstants.toList
        if let .inductInfo i := ci then ns := ns ++ i.ctors
        todo := ns ++ todo
  return (seen, !todo.isEmpty)

/-- `<decl>._native.bv_decide.ax_*`, by name (as `tools/audit/Audit.lean`'s `isBvCertName`). -/
def isBvCertName (c : Name) : Bool :=
  match c with
  | .str (.str (.str _ "_native") "bv_decide") s => s.startsWith "ax_"
  | _ => false

def allowed (count : Name) (m : Name) : Bool :=
  [count, `Init, `Lean, `Std, `Iris, `Batteries, `Qq].any (fun p => p.isPrefixOf m)

structure Opts where
  full : Bool := false
  forbid : List Name := []
  count : Name := `Weak
  quiet : Bool := false

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => .anonymous

/-- The report for one root; `true` iff its `--forbid` check passes (always `true` without `--forbid`). -/
def report (o : Opts) (root : Name) : CoreM Bool := do
  let env ← getEnv
  unless env.contains root do
    IO.println s!"MISSING {root}"; return false
  let (coneSet, truncated) := coneOf env [root] o.full
  if truncated then
    IO.println s!"TRUNCATED {root} (the walk's fuel ran out: the cone is incomplete; nothing is checked)"
    return false
  let cone := coneSet.toList
  -- the check: every constant, generated and internal ones included
  let mut bad : Array (Name × Name) := #[]
  let mut bvs : Array Name := #[]
  unless o.forbid.isEmpty do
    for n in cone do
      if isBvCertName n then bvs := bvs.push n
      let m := moduleOf env n
      if o.forbid.any (fun p => p.isPrefixOf n || p.isPrefixOf m) then bad := bad.push (m, n)
  -- the listing
  let mut rows : Array (Name × Nat × Name × Nat) := #[]
  for n in cone do
    if n.isInternal then continue
    -- Generated declarations live inside their inductive's source range: count the inductive once.
    if isAuxRecursor env n || isNoConfusion env n then continue
    match env.find? n with
    | some (.ctorInfo _) | some (.recInfo _) => continue
    | _ => pure ()
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    let (line, lines) ← match ← findDeclarationRanges? n with
      | some r => pure (r.range.pos.line, r.range.endPos.line - r.range.pos.line + 1)
      | none => pure (0, 0)
    rows := rows.push (m, line, n, lines)
  rows := rows.qsort (fun a b => a.1.toString < b.1.toString || (a.1 == b.1 && a.2.1 < b.2.1))
  let tot := rows.foldl (fun s r => s + r.2.2.2) 0
  let counted := rows.foldl (fun s r => if o.count.isPrefixOf r.1 then s + r.2.2.2 else s) 0
  IO.println s!"CONE {root} lines={tot} counted={counted} decls={rows.size} mode={if o.full then "full" else "statement"}"
  unless o.quiet do
    for (m, line, n, lines) in rows do
      IO.println s!"  {m} {n} {line} {lines}"
      unless allowed o.count m do IO.println s!"ALIEN {m} {n}"
  if o.forbid.isEmpty then return true
  for (m, n) in bad.qsort (fun a b => a.2.toString < b.2.toString) do IO.println s!"FORBIDDEN {m} {n}"
  for n in bvs.qsort (fun a b => a.toString < b.toString) do IO.println s!"BVDECIDE {n}"
  let ok := bad.isEmpty && bvs.isEmpty
  IO.println s!"FORBID {root} consts={cone.length} forbidden={bad.size} bv_decide={bvs.size} {if ok then "OK" else "FAIL"}"
  return ok

def parseOpts : Opts → List String → Opts × List String
  | o, "--full" :: rest => parseOpts { o with full := true } rest
  | o, "--quiet" :: rest => parseOpts { o with quiet := true } rest
  | o, "--forbid" :: ps :: rest =>
    parseOpts { o with forbid := (ps.splitOn ",").filter (· != "") |>.map String.toName } rest
  | o, "--count" :: p :: rest => parseOpts { o with count := p.toName } rest
  | o, rest => (o, rest)

def main (args : List String) : IO UInt32 := do
  let (o, rest) := parseOpts {} args
  match rest with
  | modName :: decls@(_ :: _) =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 1024)
    let ctx : Core.Context := { fileName := "<cone>", fileMap := default }
    let st : Core.State := { env }
    let mut ok := true
    for d in decls do
      let (r, _) ← (report o d.toName).toIO ctx st
      ok := ok && r
    return if ok then 0 else 1
  | _ =>
    IO.println "usage: lake env lean --run tools/cone/Cone.lean [--full] [--forbid P,Q] [--count P] [--quiet] <Module> <Decl>…"
    return 2
