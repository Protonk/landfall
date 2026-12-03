#!/bin/sh
# Compile the audit scratch module against the pinned library and the repository's
# own scratch objects, with warnings as errors, then kernel-replay it.
#
# Prerequisites (both are the repository's own scripts, run unchanged):
#   sh experiments/benford-extract/check-rendezvous.sh
#   sh experiments/counting-extract/check-rotation.sh
#
# Usage: sh check_scratch.sh <checkout> <scratch-dir> <module> [<module> ...]
# Objects go to <checkout>/formal/.lake/build/audit-scratch (gitignored build area).
set -eu
checkout=$1
scratch=$2
shift 2
cd "$checkout/formal"
AUDIT_SRC="$scratch" AUDIT_MODULES="$*" exec lake env sh -eu -c '
  objects="$PWD/.lake/build/audit-scratch"
  mkdir -p "$objects"
  export LEAN_PATH="$objects:$PWD/.lake/build/counting-extract:$PWD/.lake/build/benford-extract:$LEAN_PATH"
  for module in $AUDIT_MODULES; do
    lean -DwarningAsError=true -R "$AUDIT_SRC" -o "$objects/$module.olean" "$AUDIT_SRC/$module.lean"
  done
  leanchecker -v $AUDIT_MODULES
'
