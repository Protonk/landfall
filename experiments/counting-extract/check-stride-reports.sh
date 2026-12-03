#!/bin/sh
# After the maintained build and check-rendezvous.sh, replay the old and extended receivers.
set -eu
cd "$(dirname "$0")/../../formal"
exec lake env sh -eu -c '
  objects="$PWD/.lake/build/stride-reports"
  mkdir -p "$objects"
  export LEAN_PATH="$objects:$PWD/.lake/build/benford-extract:$LEAN_PATH"
  review=../audits/astra-benford-integration
  src=../experiments/counting-extract
  lean -DwarningAsError=true -R "$review" -o "$objects/ReleaseObserver.olean" "$review/ReleaseObserver.lean"
  lean -DwarningAsError=true -R "$src" -o "$objects/StrideReport.olean" "$src/StrideReport.lean"
  leanchecker -v ReleaseObserver StrideReport
'
