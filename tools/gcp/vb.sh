#!/bin/bash
# usage: vb.sh <workspace-dir> <lake build args...>
# Syncs the workspace to the GCP VM (rocq-builder-bsdinis) and runs `lake build <args>` there.
# Prints the error blocks and the final status line.  Exit status = the build's.
set -o pipefail
ws=$(realpath "$1"); shift
cd "$ws" || exit 2
tag=$(basename "$ws")
ROCQ_INSTANCE=rocq-builder-bsdinis ROCQ_ZONE=us-central1-b "$(dirname "$(realpath "$0")")"/run-on-gcp -q bash -c "export PATH=\$HOME/.elan/bin:\$PATH; L=/tmp/vb-$tag.log; s=\$(date +%s); lake build $* > \$L 2>&1; rc=\$?; grep -B2 -A12 '^error' \$L | head -150; tail -1 \$L; echo \"VB EXIT \$rc ELAPSED \$(( \$(date +%s)-s ))s\"; exit \$rc"
