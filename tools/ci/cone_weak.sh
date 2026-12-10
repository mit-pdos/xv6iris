#!/usr/bin/env bash
# tools/ci/cone_weak.sh -- THE CONE CHECK of the weak tier's completeness theorem
# (plan of record rev 2, series U, §1.5 and §4 "Final acceptance" item 5;
# notes/progress/U-final.md).
#
# `Weak.Complete.rvwmo_complete` (Weak/Complete/Main.lean) says: every RVWMO
# execution of a set of label streams that a timestamp-blind program step can
# produce is a valid run of machine v2.  It is GENERIC: it must not depend on
# the Sail RISC-V model, so that its proof is about RVWMO and machine v2 alone,
# and the model enters only through its one instance `rvwmo_complete_sail`.
# This check runs tools/cone/Cone.lean on it in `--full` mode (types,
# definition bodies AND proofs) with `--forbid LeanRV64D,Sail`, and FAILS if
#   * any constant whose name or module starts with `LeanRV64D` (the generated
#     model, model/Lean_RV64D) or `Sail` (the lean-sail runtime,
#     vendor/lean-sail) is in that cone, or
#   * any `bv_decide` certificate (`<decl>._native.bv_decide.ax_*`, the
#     audit's counted family) is in it.
# It also prints the theorem's STATEMENT cone summary (what a reader vets).
# The audit (tools/ci/audit.sh --weak) pins the theorem's axioms; this pins
# what the proof is about.
#
# Needs the built tree (`lake build Weak.Complete.Main`, or --build here) and
# a machine sized for a Lean build; a few seconds (3 s measured on the build
# VM; importing the module dominates).  A truncated walk (`TRUNCATED`) fails.
#
#   tools/ci/cone_weak.sh [--build]
#
# EXIT STATUS: non-zero iff the check fails or Lean cannot load the tree.
# Output in $XV6_CI_OUT/weak (default .lake/ci/weak): cone.txt.  The summary
# is appended to $GITHUB_STEP_SUMMARY when that is set.  A CI step
# (`tools/ci/run_all.sh cone-weak`, after `build-weak` and `audit-weak`), or
# `make cone-weak` by hand.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
command -v lake >/dev/null 2>&1 || export PATH="$HOME/.elan/bin:$PATH"
MOD=Weak.Complete.Main
THM=Weak.Complete.rvwmo_complete
OUT="${XV6_CI_OUT:-.lake/ci}/weak"
build=0
for a in "$@"; do
  case "$a" in
    --build) build=1 ;;
    *) echo "cone_weak.sh: unknown argument $a" >&2; exit 2 ;;
  esac
done
mkdir -p "$OUT"
[ "$build" -eq 0 ] || lake build "$MOD"

rc=0
: > "$OUT/cone.txt"
lake env lean --run tools/cone/Cone.lean --quiet "$MOD" "$THM" >> "$OUT/cone.txt" 2>&1 || rc=$?
lake env lean --run tools/cone/Cone.lean --full --forbid LeanRV64D,Sail "$MOD" "$THM" >> "$OUT/cone.txt" 2>&1 || rc=$?
cat "$OUT/cone.txt"
if [ "$rc" -eq 0 ] && ! grep -qE "^FORBID $THM .* OK$" "$OUT/cone.txt"; then
  echo "cone_weak.sh: no FORBID … OK line for $THM" >&2; rc=1
fi

if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
  {
    echo "## Cone check: \`$THM\`"
    echo
    if [ "$rc" -eq 0 ]; then echo "No \`LeanRV64D\`/\`Sail\` constant and no \`bv_decide\` certificate in its full cone. **PASS.**"
    else echo "> :x: The cone check failed (exit $rc)."; fi
    echo
    echo '```'
    grep -E '^(CONE|FORBID|FORBIDDEN|BVDECIDE|MISSING|TRUNCATED)' "$OUT/cone.txt" | head -60
    echo '```'
  } >> "$GITHUB_STEP_SUMMARY"
fi
if [ "$rc" -eq 0 ]; then echo "cone_weak.sh: PASS ($THM is Sail-free and bv_decide-free)"
else echo "::error::cone_weak.sh: FAIL (exit $rc); see $OUT/cone.txt" >&2; fi
exit "$rc"
