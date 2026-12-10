#!/usr/bin/env python3
"""Source lints for the Lean tree (run by tools/ci/lint.sh; no toolchain needed).

Each lint guards something the BUILD cannot tell you, because the build is
green either way:

  sorry      no `sorry` / `admit` token in Xv6/, MachCSL/ or Weak/ (outside
             comments and strings).  A `sorry` only WARNS at build time; this
             is the Lean counterpart of grepping for `Admitted`.
  axiom      no `axiom` declaration in Xv6/, MachCSL/ or Weak/.  (The model's
             RiscvExtras.lean has the Sail externs; they are outside these
             trees and the axiom audit accounts for them.)
  native     no `native_decide` (it adds `Lean.ofReduceBool` to the trusted
             base; the baseline has only `bv_decide` certificates).
  trust      no other way past the kernel or into compiled code: no
             `implemented_by`, `extern`, `csimp`, `skipKernelTC`,
             `ofReduceBool`/`reduceBool`, `decide +native` or
             `native := true`.  None occurs in these trees; the Weak audit
             is not part of every CI configuration, so this token check is
             the guard that always runs.
  options    no file-level `set_option autoImplicit true` (the lakefile turns
             it off; a file turning it back on lets a typo become a variable).
  drift      MODULE DRIFT: every .lean file under Xv6/, MachCSL/ and Weak/ is
             reached, through imports, from the roots lake builds (Xv6.lean,
             MachCSL.lean, Weak.lean).  A file that is not is compiled by NOBODY -- a
             proof in it is a claim no build has checked, and CI would stay
             green over it.  This is Rocq's `_CoqProject` drift check
             (tools/proof_coverage.py --check there).  A file that is out of
             the build ON PURPOSE must say so with a row in
             tools/ci/lint_allow.txt; a row naming a file that does not
             exist, or one that IS built, is an error too.
             Also: an `import Xv6.…`/`import MachCSL.…` of a module with no
             file, and a module imported twice by one file.
  stage      no stage, lane or version token in a name of the Weak tier
             (Weak/ and Weak.lean).  A name says what a thing is; which
             stage, lane or version of the work made it is history, and
             history lives in notes/progress/.  Checked: every declared name
             (also `namespace`, `section`, `where` and `let rec` names),
             every constructor, structure and class field, the name and the
             first atom of every `macro`/`syntax`/`elab`/`notation`, and
             every path component.  A token is a camelCase or `_`-separated
             hump that is a version (`V2`, `v2`), a stage (`S0`, `S0b`,
             `s0`, `U0`; `U8`…`U128` are widths), a lane id (one capital of
             A-H or M, digits, an optional letter: `D1b`), a row file's lane
             (`RowA`, `RowCo`, `RowD`, `RowF`, `RowH`, `RowX`) or one of the
             words Lane, Stage, Spike, Series, Wip.  A hump that only looks
             like one (the decoder's quadrant `C0`, a PMA bound `B0`) has a
             `<name> # reason` row in tools/ci/stage_allow.txt; a row that
             excuses no hit is an error too.

vtest-lean/ (the device-conformance suite, outside the proof build) gets the
`sorry`, `axiom` and `options` lints only: a test there passes by compiling,
so a `sorry` would be a green test that checked nothing; its `native_decide`
is intentional, and which of its files are built is tools/vtest's business.

Rocq's comment lint (tools/comment_quote_check.py) has no counterpart: Lean
does not lex string literals inside comments, so a quotation cannot swallow a
comment terminator.

Usage: tools/lean_lint.py [--repo DIR] [--only LINT ...] [--stage-allow FILE]
Exit status 1 when any lint finds something.
"""
import argparse
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREES = ["Xv6", "MachCSL", "Weak"]
ROOTS = ["Xv6", "MachCSL", "Weak"]           # the lake default targets
# Trees outside the proof build that still must not fake a result.  vtest-lean/
# (the device-conformance suite, its own `Vtest` lake library) gets the
# `sorry`, `axiom` and `options` lints only: a test passes by COMPILING, so a
# `sorry` there would be a green test that checked nothing.  Its
# `native_decide` is how those tests evaluate the model and is intentional;
# and which of its files are built is its own manifest's business
# (tools/vtest), not the drift lint's.
SIDE_TREES = {"vtest-lean": ("sorry", "axiom", "options")}


def blank_comments_and_strings(src):
    """Replace comments (`--`, nested `/- -/`) and string literals by spaces,
    keeping every newline, so offsets and line numbers are unchanged."""
    out = list(src)
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
            else:
                if c != "\n":
                    out[i] = " "
                i += 1
        elif src.startswith("/-", i):
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                out[i] = " "
                i += 1
        elif c == '"':
            out[i] = " "
            i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\" and i + 1 < n:
                    if src[i + 1] != "\n":
                        out[i + 1] = " "
                    out[i] = " "
                    i += 2
                    continue
                if src[i] != "\n":
                    out[i] = " "
                i += 1
            if i < n:
                out[i] = " "
                i += 1
        elif c == "'" and i + 2 < n and (src[i + 2] == "'" or (src[i + 1] == "\\" and "'" in src[i + 2:i + 8])):
            # a character literal ('"', '\n', '\x41'); an identifier's prime is
            # never followed by this shape because the char before it is a letter
            if i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'!?"):
                i += 1
                continue
            j = src.index("'", i + 2 if src[i + 1] != "\\" else i + 3)
            for k in range(i, j + 1):
                out[k] = " "
            i = j + 1
        elif c == "«":
            j = src.find("»", i)
            i = (j + 1) if j >= 0 else n      # a quoted identifier: code, but skip its contents
        else:
            i += 1
    return "".join(out)


def lean_files(repo, trees=TREES):
    out = []
    for t in trees:
        for dp, _, fs in os.walk(os.path.join(repo, t)):
            for f in sorted(fs):
                if f.endswith(".lean"):
                    out.append(os.path.relpath(os.path.join(dp, f), repo))
    return sorted(out)


# a token that is not part of a longer identifier (Lean identifiers may hold . _ ' ! ?)
def _token(word):
    return re.compile(r"(?<![\w.'!?«])%s(?![\w'!?»])" % re.escape(word))


TOKEN_LINTS = [
    ("sorry", _token("sorry"), "`sorry`"),
    ("sorry", _token("admit"), "`admit` (the tactic is `sorry`)"),
    ("sorry", _token("sorryAx"), "`sorryAx`"),
    ("native", _token("native_decide"), "`native_decide`"),
    ("trust", _token("implemented_by"), "`implemented_by` (compiled code in place of the definition)"),
    ("trust", _token("extern"), "`extern` (compiled code in place of the definition)"),
    ("trust", _token("csimp"), "`csimp` (a compiler rewrite)"),
    ("trust", re.compile(r"skipKernelTC(?![\w'!?])"), "`skipKernelTC` (skips the kernel)"),
    ("trust", _token("ofReduceBool"), "`ofReduceBool` (trusts compiled evaluation)"),
    ("trust", _token("reduceBool"), "`reduceBool` (trusts compiled evaluation)"),
    ("trust", re.compile(r"(?<![\w])\+native(?![\w'!?])"), "`+native` (`decide +native`: compiled evaluation)"),
    ("trust", re.compile(r"(?<![\w])native[ \t]*:=[ \t]*true"), "`native := true` (compiled evaluation)"),
]
AXIOM_RE = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t\n]*)?(?:(?:private|protected|noncomputable|unsafe)[ \t]+)*axiom[ \t]", re.M)
AUTOIMPL_RE = re.compile(r"set_option[ \t]+(?:relaxedAutoImplicit|autoImplicit)[ \t]+true")
CANDIDATE_RE = re.compile(r"sorry|admit|native|axiom|utoImplicit|implemented_by|extern|csimp|skipKernelTC|educeBool")
IMPORT_RE = re.compile(r"^[ \t]*(?:public[ \t]+|meta[ \t]+|private[ \t]+)*import[ \t]+(?:all[ \t]+)?(\S+)", re.M)


def lint_text(path, src):
    """-> [(lint, path, line, message)] for the per-file token lints."""
    # the blanking pass is a character loop; skip it for the (many, some huge)
    # files in which no lint could fire even counting comments
    if not CANDIDATE_RE.search(src):
        return []
    code = blank_comments_and_strings(src)
    out = []

    def line_of(off):
        return code.count("\n", 0, off) + 1

    for lint, rx, what in TOKEN_LINTS:
        for m in rx.finditer(code):
            out.append((lint, path, line_of(m.start()), what))
    for m in AXIOM_RE.finditer(code):
        out.append(("axiom", path, line_of(m.end()), "an `axiom` declaration"))
    for m in AUTOIMPL_RE.finditer(code):
        out.append(("options", path, line_of(m.start()), "`" + " ".join(m.group(0).split()) + "`"))
    return out


def imports_of(src):
    """The modules a file imports.  Imports are the file's header: the scan
    stops at the first line that is neither an import, a comment nor blank
    (so it never walks the megabytes of a generated image)."""
    out, depth = [], 0
    for line in src.split("\n"):
        s = line
        if depth:
            if "-/" not in s:
                continue
            depth, s = 0, s.split("-/", 1)[1]
        s = s.split("--")[0].strip()
        if s.startswith("/-"):
            if "-/" not in s[2:]:
                depth = 1
            continue
        if not s or s in ("module", "prelude"):
            continue
        m = IMPORT_RE.match(s)
        if not m:
            break
        out.append(m.group(1))
    return out


def module_of(rel):
    return rel[:-len(".lean")].replace(os.sep, ".")


def read_allow(path):
    """tools/ci/lint_allow.txt: `<file> # reason` rows -> [file]."""
    rows = []
    if os.path.exists(path):
        for raw in open(path, encoding="utf-8"):
            line = raw.split("#")[0].strip()
            if line:
                rows.append(line)
    return rows


def lint_drift(repo, sources, allow):
    """sources: {relpath: text} for every .lean of the trees plus the root files."""
    out = []
    mod_file = {module_of(p): p for p in sources}
    imports = {}
    for p, src in sources.items():
        imps = imports_of(src)
        seen = set()
        for i in imps:
            if i in seen:
                out.append(("drift", p, 0, f"imports {i} twice"))
            seen.add(i)
            if i.split(".")[0] in TREES and i not in mod_file:
                out.append(("drift", p, 0, f"imports {i}, which has no file"))
        imports[module_of(p)] = imps
    reached, stack = set(), [r for r in ROOTS if r in mod_file]
    for r in ROOTS:
        if r not in mod_file:
            out.append(("drift", r + ".lean", 0, "the root file lake builds is missing"))
    while stack:
        m = stack.pop()
        if m in reached:
            continue
        reached.add(m)
        stack.extend(i for i in imports.get(m, ()) if i in mod_file)
    allowed = set(allow)
    for m, p in sorted(mod_file.items()):
        if m not in reached and p not in allowed:
            out.append(("drift", p, 0,
                        "is not reached from Xv6.lean / MachCSL.lean / Weak.lean, so no build compiles it; "
                        "import it, or add a row to tools/ci/lint_allow.txt saying it is out "
                        "of the build on purpose"))
    for p in sorted(allowed):
        if p not in sources:
            out.append(("drift", p, 0, "tools/ci/lint_allow.txt names it, but no such file exists "
                                       "-- drop the stale row"))
        elif module_of(p) in reached:
            out.append(("drift", p, 0, "tools/ci/lint_allow.txt says it is out of the build, "
                                       "but it is imported -- the row is a lie about the build"))
    return out


# THE STAGE LINT: the trees (and their root files) whose names carry no stage, lane or version token
STAGE_TREES = ["Weak"]
STAGE_ALLOW = "tools/ci/stage_allow.txt"        # `<name> # reason`; a row that excuses no hit is an error
# a hump: capitals then digits (`V2`, `S0b`, `RW1`), a run of capitals, a word with its digits (`isa2`), digits
_HUMP = re.compile(r"[A-Z]+[0-9]+[a-z]?(?![a-z])|[A-Z]+(?![a-z])|[A-Z]?[a-z]+[0-9]*|[0-9]+")
STAGE_HUMP = re.compile(r"^(?:[Vv][0-9]+|[Ss][0-9]+b?|U(?!(?:8|16|32|64|128)$)[0-9]+[a-z]?|[A-HM][0-9]+[a-z]?)$")
STAGE_WORD = re.compile(r"^(?:Lane|Stage|Spike|Series|Wip)$")
LANE_ROW = re.compile(r"Row(?:A|Co|D|F|H|X)(?![a-z])")          # the row files' lane letters; `RowKit` passes
_ATTRS = r"(?:@\[[^\]]*\][ \t\n]*)*"
_MODS = (r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|local|scoped(?:\[[^\]]*\])?|public|meta)"
         r"[ \t]+)*")
_IDENT = r"([^\W\d][\w.'!?]*)"
DECL_NAME = re.compile(r"^[ \t]*" + _ATTRS + _MODS +
                       r"(theorem|lemma|def|abbrev|structure|class[ \t]+inductive|inductive|class|instance|opaque|"
                       r"axiom|namespace|section)[ \t]+([^\s:({\[⦃]+)", re.M)
_BLOCK = re.compile(r"^" + _ATTRS + _MODS + r"(class[ \t]+inductive|inductive|structure|class)\b[^\n]*", re.M)
_CMD0 = re.compile(r"^\S", re.M)                # a block runs to the next column-0 command
CTOR = re.compile(r"^[ \t]*\|[ \t]*([\w.'!?]+)", re.M)
FIELD = re.compile(r"^[ \t]+([\w'!?]+)[ \t]*(?:\{[^}]*\}[ \t]*|\([^)]*\)[ \t]*|\[[^\]]*\][ \t]*|⦃[^⦄]*⦄[ \t]*)*:(?!=)",
                   re.M)
HEAD = re.compile(r"^[ \t]*" + _ATTRS + _MODS +
                  r"(?:macro|syntax|elab|notation|notation3|infix|infixl|infixr|prefix|postfix)(?![\w'!?])", re.M)
_HEAD_NAME = re.compile(r"\(name[ \t]*:=[ \t]*([^\s)]+)[ \t]*\)")
_HEAD_ATOM = re.compile(r'"((?:[^"\\\n]|\\.)*)"')
_WHERE = re.compile(r"^([ \t]*)where[ \t]*$", re.M)                 # a `where` of auxiliary declarations
_AUX = re.compile(r"^([ \t]+)" + _MODS + _IDENT)
LET_REC = re.compile(r"\blet[ \t]+rec[ \t]+" + _IDENT)


def stage_hits(name):
    """-> the stage, lane or version humps of a name, a dotted name or a
    path (split at `.`, `_` and `/`, then into camelCase humps)."""
    out = []
    for part in re.split(r"[._/]", name):
        out += [h for h in _HUMP.findall(part) if STAGE_HUMP.match(h) or STAGE_WORD.match(h)]
        out += LANE_ROW.findall(part)
    return out


def stage_name_hits(name, allow=frozenset(), used=None):
    """stage_hits of a (dotted) name, less what the allow list excuses: a
    row naming the whole name, or one of its dotted components.  Every row
    that excuses a hit is added to `used`."""
    if name in allow:
        if used is not None and stage_hits(name):
            used.add(name)
        return []
    out = []
    for comp in name.split("."):
        hs = stage_hits(comp)
        if hs and comp in allow:
            if used is not None:
                used.add(comp)
            continue
        out += hs
    return out


def read_stage_allow(path):
    """tools/ci/stage_allow.txt: `<name> # reason` rows -> {name}."""
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8") as fh:
        return {l.split("#")[0].strip() for l in fh if l.split("#")[0].strip()}


def _where_names(code):
    """(offset, name) of the declarations of every standalone `where`: the
    lines at the least indentation of the block below it."""
    out = []
    for w in _WHERE.finditer(code):
        col, rows = len(w.group(1)), []
        off = w.end() + 1
        while off < len(code):
            eol = code.find("\n", off)
            eol = len(code) if eol < 0 else eol
            line = code[off:eol]
            if line.strip():
                ind = len(line) - len(line.lstrip())
                if ind <= col:
                    break
                rows.append((ind, off, line))
            off = eol + 1
        least = min((r[0] for r in rows), default=None)
        for ind, off, line in rows:
            m = _AUX.match(line) if ind == least else None
            if m:
                out.append((off + m.start(2), m.group(2)))
    return out


def lint_stage(path, src, allow=frozenset(), used=None, code=None):
    """-> [(lint, path, line, message)]: the stage, lane and version tokens
    in one file's path and in the names it declares (comments and strings
    are not names; local binders are not checked)."""
    code = blank_comments_and_strings(src) if code is None else code
    out = []

    def check(off, what, name):
        hs = stage_name_hits(name, allow, used)
        if hs:
            out.append(("stage", path, code.count("\n", 0, off) + 1,
                        f"{what} `{name}` carries the stage/lane/version token `{hs[0]}` "
                        f"(a name says what a thing is; its history goes to notes/progress/)"))

    stem = path[:-len(".lean")] if path.endswith(".lean") else path
    for comp in stem.split("/"):
        hs = stage_name_hits(comp, allow, used)
        if hs:
            out.append(("stage", path, 0, f"path component `{comp}` carries the stage/lane/version token `{hs[0]}`"))
    for m in DECL_NAME.finditer(code):
        kw = m.group(1)
        check(m.start(2), kw if kw in ("namespace", "section") else "declared name", m.group(2))
    for m in _BLOCK.finditer(code):
        e = _CMD0.search(code, m.end() + 1)
        end = e.start() if e else len(code)
        rx, what = (CTOR, "constructor") if m.group(1).endswith("inductive") else (FIELD, "field")
        for c in rx.finditer(code, m.end(), end):
            # `mk ::` names a structure's constructor
            check(c.start(1), "constructor" if code.startswith("::", c.end() - 1) else what, c.group(1))
    for m in HEAD.finditer(code):
        eol = src.find("\n", m.end())
        rest = src[m.end():len(src) if eol < 0 else eol]
        a = _HEAD_ATOM.search(rest)
        n = _HEAD_NAME.search(rest[:a.start()] if a else rest)
        if n:
            check(m.end() + n.start(1), "syntax name", n.group(1))
        if a and a.group(1).strip():
            check(m.end() + a.start(1), "syntax atom", a.group(1).strip())
    for off, name in _where_names(code):
        check(off, "`where` declaration", name)
    for m in LET_REC.finditer(code):
        check(m.start(1), "`let rec` declaration", m.group(1))
    return sorted(out, key=lambda f: f[2])


def lint_stage_tree(repo, sources, stage_allow=STAGE_ALLOW):
    """The stage lint over STAGE_TREES and their root files; sources =
    {relpath: text}.  stage_allow is relative to repo unless absolute."""
    allow_path = stage_allow if os.path.isabs(stage_allow) else os.path.join(repo, stage_allow)
    allow, used, out = read_stage_allow(allow_path), set(), []
    for p in sorted(sources):
        if any(p == t + ".lean" or p.startswith(t + "/") for t in STAGE_TREES):
            out += lint_stage(p, sources[p], allow, used)
    for n in sorted(allow - used):
        out.append(("stage", stage_allow, 0, f"the row `{n}` excuses no stage/lane/version token of a name "
                                             "-- drop the stale row"))
    return out


def run(repo, only=None, stage_allow=STAGE_ALLOW):
    files = lean_files(repo)
    sources = {}
    for p in files + [r + ".lean" for r in ROOTS]:
        full = os.path.join(repo, p)
        if os.path.exists(full):
            sources[p] = open(full, encoding="utf-8").read()
    found = []
    nside = 0
    for p in files:
        found += lint_text(p, sources[p])
    if not only or "stage" in only:
        found += lint_stage_tree(repo, sources, stage_allow)
    found += lint_drift(repo, sources, read_allow(os.path.join(repo, "tools/ci/lint_allow.txt")))
    for tree, lints in SIDE_TREES.items():
        if not os.path.isdir(os.path.join(repo, tree)):
            continue
        side = lean_files(repo, [tree])
        for p in side:
            with open(os.path.join(repo, p), encoding="utf-8") as fh:
                found += [f for f in lint_text(p, fh.read()) if f[0] in lints]
        nside += len(side)
    if only:
        found = [f for f in found if f[0] in only]
    return found, len(files) + nside


LINTS = ("sorry", "axiom", "native", "trust", "options", "drift", "stage")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=REPO)
    ap.add_argument("--only", nargs="+", choices=LINTS)
    ap.add_argument("--stage-allow", default=STAGE_ALLOW,
                    help="the stage lint's allow list (default %(default)s, relative to --repo)")
    a = ap.parse_args(argv)
    found, nfiles = run(os.path.abspath(a.repo), a.only, a.stage_allow)
    for lint, path, line, msg in found:
        where = f"{path}:{line}" if line else path
        print(f"lint[{lint}]: {where}: {msg}")
    names = a.only or list(LINTS)
    if found:
        print(f"lint: {len(found)} finding(s) in {nfiles} files ({', '.join(names)})")
        return 1
    print(f"lint: ok ({nfiles} files; {', '.join(names)})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
