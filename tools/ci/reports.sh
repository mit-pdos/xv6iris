#!/usr/bin/env bash
# tools/ci/reports.sh [BUILD_LOG] | --weak
#
# The post-build reports, in the order Rocq's ci.yml runs them, against the
# tree `lake build Xv6 MachCSL` just built:
#
#   1. environment facts  tools/ci/envfacts.sh          -> .lake/ci/envfacts.tsv
#   2. build profile      tools/proof_profile.py         -> .lake/ci/profile/report.md   (informational)
#   3. proof coverage     tools/proof_coverage.py --check -> .lake/ci/coverage.md        (BLOCKING)
#   4. dead code          tools/find_dead.py              -> .lake/ci/dead.md            (informational)
#
# BUILD_LOG is the timed log of tools/ci/timed_build.sh; without it the
# profile is skipped.  Each report is printed and, when $GITHUB_STEP_SUMMARY
# is set, appended to the job summary.
#
# EXIT STATUS: non-zero iff the environment facts could not be produced (a
# top theorem of tools/ci/roots.txt is gone, a stale allowlist row) or the
# coverage check failed (a kernel function that is not proven, linked and
# reached and has no row in tools/ci/coverage_allow.txt; a user function of
# the baseline that regressed; a stale manifest/allow row).  The coverage
# report is written before the status is decided -- a failing run is exactly
# when you want to read it.  The profile and the dead-code report never fail
# the step.
#
# For source-file attribution in the coverage report, check out xv6-riscv/
# first (best effort, as Rocq's CI does; the numbers do not depend on it):
#     test -d xv6-riscv || timeout 60 git clone --depth 1 \
#         https://github.com/mit-pdos/xv6-riscv xv6-riscv || true
#
# --weak: THE WEAK TIER'S DEAD-CODE REPORT instead (CI step reports-weak,
# after cone-weak, on the tree `lake build Weak` built): it builds the litmus
# driver Weak.Prom.SailOracle (no part of `Weak`), runs envfacts on Weak with
# the roots tools/ci/roots-weak.txt + tools/ci/dead_allow_weak.txt (dead-code
# facts only), and tools/find_dead.py --live-names on them:
#   .lake/ci/weak/envfacts.tsv, .lake/ci/weak/dead.md, .lake/ci/weak/dead.tsv
# (dead.tsv: one row per unreached declaration with its source range and a
# key, delete | rfl-simp | named-live | generated | contract | kept).
# Informational; non-zero only when the facts cannot be produced (the driver
# does not build, a root of roots-weak.txt is gone, a stale allowlist row).
#
# Runs lean: on the build machine only (README: "Build").
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
LOG=${1:-}
OUT=.lake/ci
SUMMARY=${GITHUB_STEP_SUMMARY:-/dev/null}
mkdir -p "$OUT"

if [ "${1:-}" = "--weak" ]; then
  # THE WEAK TIER'S DEAD-CODE REPORT (U-final §8 item 22; CI step reports-weak, after cone-weak, on the tree
  # `lake build Weak` built).  The roots: tools/ci/roots-weak.txt + tools/ci/dead_allow_weak.txt (the oracle
  # driver's `main` and the rows kept on purpose).  Informational, but non-zero when the facts cannot be produced
  # (a missing root, a stale allowlist row): a report that would silently be empty.
  W="$OUT/weak"; mkdir -p "$W"; rm -f "$W/dead.md" "$W/dead.tsv"
  # the driver is no part of `Weak` (tools/ci/lint_allow.txt): build it, so that what its `main` runs is live
  lake build Weak.Prom.SailOracle -q || { echo "reports --weak: building Weak.Prom.SailOracle failed" >&2; exit 1; }
  XV6_ENVFACTS_IMPORTS=Weak,Weak.Prom.SailOracle XV6_ENVFACTS_LOCAL=Weak XV6_ENVFACTS_DEAD_ONLY=1 \
  XV6_ENVFACTS_ROOTS=tools/ci/roots-weak.txt XV6_ENVFACTS_ALLOW=tools/ci/dead_allow_weak.txt \
    tools/ci/envfacts.sh "$W/envfacts.tsv" || { echo "reports --weak: envfacts failed" >&2; exit 1; }
  python3 tools/find_dead.py --facts "$W/envfacts.tsv" --umbrella Weak --roots-file tools/ci/roots-weak.txt \
    --allow-file tools/ci/dead_allow_weak.txt --live-names --triage --top 40 \
    --md-out "$W/dead.md" --tsv-out "$W/dead.tsv" || true
  [ -f "$W/dead.md" ] && cat "$W/dead.md" >> "$SUMMARY"
  exit 0
fi

tools/ci/envfacts.sh "$OUT/envfacts.tsv" || { echo "reports: envfacts failed" >&2; exit 1; }

if [ -n "$LOG" ]; then
  python3 tools/proof_profile.py --build-log "$LOG" --out-dir "$OUT/profile" --top 30 > /dev/null || true
  [ -f "$OUT/profile/report.md" ] && cat "$OUT/profile/report.md" | tee -a "$SUMMARY"
else
  echo "reports: no build log given, profile skipped"
fi

rc=0
# one run each: the markdown for the summary and the text for the log
rm -f "$OUT/coverage.txt" "$OUT/dead.md"
python3 tools/proof_coverage.py --facts "$OUT/envfacts.tsv" --format md \
  --out "$OUT/coverage.md" --text-out "$OUT/coverage.txt" --check || rc=$?
cat "$OUT/coverage.md" >> "$SUMMARY"
[ -f "$OUT/coverage.txt" ] && sed -n '1,/^legend/p' "$OUT/coverage.txt"

python3 tools/find_dead.py --facts "$OUT/envfacts.tsv" --triage --top 40 --md-out "$OUT/dead.md" || true
[ -f "$OUT/dead.md" ] && cat "$OUT/dead.md" >> "$SUMMARY"

if [ "$rc" -ne 0 ]; then
  echo "::error::proof coverage check failed; see the step summary ($OUT/coverage.md)."
fi
exit "$rc"
