#!/bin/bash
# usage: vrun.sh <workspace-dir> '<shell command>'   — sync the workspace to the VM and run the command in its tree
ws=$(realpath "$1"); shift
cd "$ws" || exit 2
ROCQ_INSTANCE=rocq-builder-bsdinis ROCQ_ZONE=us-central1-b "$(dirname "$(realpath "$0")")"/run-on-gcp -q bash -c "export PATH=\$HOME/.elan/bin:\$PATH; $*"
