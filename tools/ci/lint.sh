#!/usr/bin/env bash
# tools/ci/lint.sh -- every source check that needs no Lean toolchain, in one
# place.  Seconds; run it before the build (CI) and before a commit.
#
#   layering   tools/check_layering.sh: the Spec/Proof/Link import discipline
#              (a Spec imports no Code/Proof/Link file, a Proof no other
#              Proof or Link, and only Link files import Proof files)
#   sorry      no `sorry`/`admit` in Xv6/, MachCSL/, Weak/ or vtest-lean/
#   axiom      no `axiom` declaration there
#   native     no `native_decide`
#   trust      no other kernel bypass or compiled-code override
#              (`implemented_by`, `extern`, `csimp`, `skipKernelTC`,
#              `ofReduceBool`, `decide +native`, `native := true`)
#   options    no file turning `autoImplicit` back on
#   drift      every .lean under Xv6/, MachCSL/ and Weak/ is imported from
#              the roots lake builds (a file that is not is checked by nobody)
#   toolchain  the pins agree: lean-toolchain of the package, of the model
#              and of lean-sail; lakefile.toml's iris revision and
#              lake-manifest.json's (tools/ci/toolchain_check.sh)
#   roots      tools/ci/roots.txt (the cone the coverage and dead-code
#              reports are about) and tools/audit/baseline.json (the theorems
#              whose axioms are audited) name the same top theorems; so do
#              their weak-tier twins tools/ci/roots-weak.txt and
#              tools/audit/baseline-weak.json (`tools/ci/audit.sh --weak`);
#              item 2's hook guard (only the tie Weak.Emit.riscvStepP_opaque
#              reaches the model's reservation hook xv6_resv_matches, and it
#              does) and policy-binder check (every verdict root
#              `<row>_forbidden`, `<row>_rvwmo`, their `_valid` forms and
#              `<t>_rvwmo_allowed` is stated `(Pr : BitVec 64 → Bool)` and uses
#              Pr, comments excluded)
#   delgrep    stage series U's deletion grep (tools/ci/delgrep_weak.py): no
#              code in Weak/ names a construct series U deleted
#
# The six lints after layering, and stage (no stage, lane or version token in a
# name or path of the Weak tier), are tools/lean_lint.py (see its docstring for what
# each guards).  Rocq's tools/comment_quote_check.py has no counterpart:
# Lean does not lex strings inside comments.
#
# EVERY lint runs even after one fails, so one run reports everything; the
# exit status is non-zero if any did.
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
rc=0
tools/check_layering.sh || rc=1
python3 tools/lean_lint.py || rc=1
python3 tools/ci/delgrep_weak.py || rc=1
tools/ci/toolchain_check.sh || rc=1
python3 - <<'PY' || rc=1
import json, os, sys
def check(rootsf, basef, what):
    roots = [l.split("#")[0].strip() for l in open(rootsf, encoding="utf-8")]
    roots = {r for r in roots if r}
    if not os.path.exists(basef):
        print("roots: ok (%d %s top theorems; no %s to compare with)" % (len(roots), what, basef))
        return 0
    audited = {t["name"] for t in json.load(open(basef))["theorems"]}
    bad = 0
    for n in sorted(roots - audited):
        print("roots: %s is in %s but its axioms are not audited (%s)" % (n, rootsf, basef)); bad = 1
    for n in sorted(audited - roots):
        print("roots: %s is audited (%s) but is not a root (%s)" % (n, basef, rootsf)); bad = 1
    if not bad:
        print("roots: ok (%d %s top theorems, the audited ones)" % (len(roots), what))
    return bad
bad = check("tools/ci/roots.txt", "tools/audit/baseline.json", "Xv6/MachCSL")
if os.path.exists("tools/ci/roots-weak.txt") or os.path.exists("tools/audit/baseline-weak.json"):
    if not os.path.exists("tools/ci/roots-weak.txt"):
        print("roots: tools/audit/baseline-weak.json exists but tools/ci/roots-weak.txt does not"); bad = 1
    else:
        bad |= check("tools/ci/roots-weak.txt", "tools/audit/baseline-weak.json", "Weak")
        # THE HOOK GUARD (item 2): only the tie reaches the model's reservation hook, and the tie does
        bw = "tools/audit/baseline-weak.json"
        if os.path.exists(bw):
            hook, tie = "LeanRV64D.Functions.xv6_resv_matches", "Weak.Emit.riscvStepP_opaque"
            ents = {t["name"]: t for t in json.load(open(bw))["theorems"]}
            g = 0
            for n in sorted(n for n, t in ents.items() if hook in t["opaques"] and n != tie):
                print("roots: %s reaches %s; state it for every reservation policy (item 2)" % (n, hook)); g = 1
            if tie not in ents or hook not in ents[tie]["opaques"]:
                print("roots: %s (riscvStepP at the model's own hook IS MachCSL.riscvStep) must be a root reaching %s"
                      % (tie, hook)); g = 1
            if not g:
                print("roots: ok (only %s reaches %s)" % (tie, hook))
            bad |= g
        # THE POLICY BINDER (item 2): every verdict root -- <row>_forbidden, <row>_rvwmo, their _valid forms and
        # <t>_rvwmo_allowed, the row ONE token -- binds (Pr : BitVec 64 → Bool) explicitly and uses Pr; the
        # sources are read with comments and strings blanked, so a docstring cannot stand in for the theorem
        import glob, re, importlib.util
        spec = importlib.util.spec_from_file_location("lean_lint", "tools/lean_lint.py")
        ll = importlib.util.module_from_spec(spec); spec.loader.exec_module(ll)
        srcs = [ll.blank_comments_and_strings(open(f, encoding="utf-8").read())
                for f in sorted(glob.glob("Weak/**/*.lean", recursive=True))]
        wr = sorted({l.split("#")[0].strip() for l in open("tools/ci/roots-weak.txt", encoding="utf-8")} - {""})
        VERDICT = re.compile(r"^[A-Za-z0-9]+_(?:forbidden|rvwmo)(?:_valid)?$|^[A-Za-z0-9]+_rvwmo_allowed$")
        nv = 0
        for n in wr:
            s = n.split(".")[-1]
            if not VERDICT.match(s):
                continue
            nv += 1
            p = re.compile(r"^theorem\s+(?:_root_\.)?(?:[\w.]*\.)?%s\s+\(Pr : BitVec 64 → Bool\) :(.*?):="
                           % re.escape(s), re.M | re.S)
            ms = [m for t in srcs for m in p.finditer(t)]
            if len(ms) != 1 or not re.search(r"\bPr\b", ms[0].group(1)):
                print("roots: %s is not stated for every reservation policy: `theorem %s (Pr : BitVec 64 → Bool) : … Pr …`"
                      " (item 2)" % (n, s)); bad = 1
        print("roots: %d verdict roots checked for the reservation-policy binder" % nv)
sys.exit(bad)
PY
if [ "$rc" -eq 0 ]; then echo "lint.sh: all lints passed"; else echo "lint.sh: FAILED (see above)"; fi
exit "$rc"
