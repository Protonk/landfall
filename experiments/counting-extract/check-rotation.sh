#!/bin/sh
# Run after the benford-extract scratch build. Keep the new object separate.
set -eu
cd "$(dirname "$0")/../../formal"
lake build +Mathlib.NumberTheory.Padics.PadicVal.Basic \
  +Mathlib.Topology.Algebra.Group.SubmonoidClosure +Mathlib.Topology.Instances.AddCircle.DenseSubgroup
exec lake env sh -eu -c '
  src=../experiments/counting-extract
  objects="$PWD/.lake/build/counting-extract"
  mkdir -p "$objects"
  export LEAN_PATH="$objects:$PWD/.lake/build/benford-extract:$LEAN_PATH"
  lean -DwarningAsError=true -R "$src" -o "$objects/IssuedRotation.olean" "$src/IssuedRotation.lean"
  leanchecker -v IssuedRotation
'
