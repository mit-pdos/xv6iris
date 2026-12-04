#!/bin/bash
# usage: vlean.sh <workspace-dir> <file.lean relative to the workspace>
# Syncs and elaborates ONE file on the VM against the built tree (`lake env lean <file>`); prints its output.
ws=$(realpath "$1"); f="$2"
cd "$ws" || exit 2
ROCQ_INSTANCE=rocq-builder-bsdinis ROCQ_ZONE=us-central1-b "$(dirname "$(realpath "$0")")"/run-on-gcp -q bash -c "export PATH=\$HOME/.elan/bin:\$PATH; lake env lean $f 2>&1 | head -200; echo \"VLEAN EXIT \${PIPESTATUS[0]}\""
