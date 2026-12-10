#!/usr/bin/env bash
# tools/ci/audit.sh [--build] -- THE ASSUMPTION AUDIT (Rocq: `make audit-all-only`,
# CI step "Assumption audits").
#
# Runs tools/audit/Audit.lean against an ALREADY-BUILT tree: the axioms of each
# top theorem, the `opaque` constants in its cone and the Sail platform hooks,
# checked against tools/audit/baseline.json.  That file's header says what a
# reader must trust.  ~3 s (a native executable, built here if CI's build
# step has not), ~5 GB.
#
#   --build   `lake build Xv6 MachCSL` first (Rocq's `make audit` vs `audit-only`).
#             Without it a stale .lake/build is audited as it stands.
#   --weak    audit the weak-memory tier's top theorems instead
#             (tools/ci/roots-weak.txt: completeness Complete.rvwmo_complete /
#             rvwmo_complete_sail, the base logic's adequacy, every row's
#             <row>_forbidden / <row>_rvwmo / <row>_mach, the allowed witnesses) against
#             tools/audit/baseline-weak.json, importing the root module
#             `Weak` ($XV6_AUDIT_MODULES below: the whole Weak tree but the
#             oracle driver, so the tree-wide `sorryAx` check reaches every
#             Weak module, and a root that moves needs no list update); output
#             in $XV6_CI_OUT/weak.  With --build, `lake build Weak` first.  To regenerate the baseline after a root changes:
#             run this once, read $XV6_CI_OUT/weak/audit.json (each theorem's
#             `axioms` and `opaques`) and copy them in; lint.sh checks that the
#             two lists name the same theorems.  The cone check of the
#             Sail-free completeness theorem is tools/ci/cone_weak.sh.
#
# EXIT STATUS: non-zero iff the audit fails (an axiom or opaque outside the
# baseline, a stale baseline entry, a `sorryAx` anywhere in the imported
# tree: MachCSL/Xv6, or with --weak everything `Weak` imports) or Lean cannot
# load the tree.  No pipe masks it.
#
# Output in $XV6_CI_OUT (default .lake/ci): audit.json, audit.md, audit.log.
# The summary is also appended to $GITHUB_STEP_SUMMARY when that is set.
#
# Needs a machine sized for a Lean build (README: "Build"): run it on
# a build server or in CI, e.g.
#   tools/ci/audit.sh
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
command -v lake >/dev/null 2>&1 || export PATH="$HOME/.elan/bin:$PATH"
export XV6_CI_OUT="${XV6_CI_OUT:-.lake/ci}"
build=0; weak=0
for a in "$@"; do
  case "$a" in
    --build) build=1 ;;
    --weak) weak=1 ;;
    *) echo "audit.sh: unknown argument $a" >&2; exit 2 ;;
  esac
done
if [ "$weak" -eq 1 ]; then
  export XV6_CI_OUT="$XV6_CI_OUT/weak"
  # The root module: every Weak module but the oracle driver (lint's module-drift check keeps it so).
  export XV6_AUDIT_MODULES="Weak"
  export XV6_AUDIT_BASELINE="tools/audit/baseline-weak.json"
fi
mkdir -p "$XV6_CI_OUT"
rm -f "$XV6_CI_OUT/audit.json" "$XV6_CI_OUT/audit.md"

if [ "$build" -eq 1 ]; then
  if [ "$weak" -eq 1 ]; then lake build ${XV6_AUDIT_MODULES//,/ }; else lake build Xv6 MachCSL; fi
fi

if [ "$weak" -eq 1 ] && [ ! -f "$XV6_AUDIT_BASELINE" ]; then
  echo "audit.sh --weak: $XV6_AUDIT_BASELINE is missing (regenerate it from tools/ci/roots-weak.txt: see --weak above)" >&2
  exit 1
fi

rc=0
# tools/audit/Audit.lean is a native executable in its own lake package (its
# header): build it (nothing to do when up to date; CI builds it alongside
# the proofs), then run it on the built tree through `lake env`.
lake -d tools/audit build audit -q > "$XV6_CI_OUT/audit.log" 2>&1 || rc=$?
if [ "$rc" -eq 0 ]; then
  lake env tools/audit/.lake/build/bin/audit >> "$XV6_CI_OUT/audit.log" 2>&1 || rc=$?
fi
cat "$XV6_CI_OUT/audit.log"

if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
  if [ -f "$XV6_CI_OUT/audit.md" ]; then
    cat "$XV6_CI_OUT/audit.md" >> "$GITHUB_STEP_SUMMARY"
  else
    {
      echo "## Assumption audit"
      echo
      echo "> :x: \`tools/audit/Audit.lean\` did not run (exit $rc)."
      echo
      echo '```'
      tail -40 "$XV6_CI_OUT/audit.log"
      echo '```'
    } >> "$GITHUB_STEP_SUMMARY"
  fi
fi

if [ "$rc" -ne 0 ]; then
  echo "::error::The assumption audit failed (exit $rc); see $XV6_CI_OUT/audit.md." >&2
fi
exit "$rc"
