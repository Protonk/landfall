#!/bin/sh
# Compile and kernel-replay the scratch modules against Landfall's pinned imports.
set -eu
cd "$(dirname "$0")/../../formal"
exec lake env sh -eu -c '
  src=../experiments/benford-extract
  objects="$PWD/.lake/build/benford-extract"
  mkdir -p "$objects"
  export LEAN_PATH="$objects:$LEAN_PATH"
  modules="AfterRelease Rendezvous RefinedTravel FeedbackRange ReportDeadline PulseFeedback FeedbackRegisters ContactCriterion SymbolicMotion PrefixContact ActuatorContact CompetingClocks"
  for module in $modules; do
    lean -DwarningAsError=true -R "$src" -o "$objects/$module.olean" "$src/$module.lean"
  done
  leanchecker -v $modules
  lean -DwarningAsError=true --run "$src/RendezvousTrace.lean"
  lean -DwarningAsError=true --run "$src/FeedbackTrace.lean"
  lean -DwarningAsError=true --run "$src/ContactTrace.lean"
'
