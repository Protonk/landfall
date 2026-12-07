#!/bin/sh
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
rocqdir=$(dirname "$src")
IFS=, read -r compiler core stdlib < "$rocqdir/toolchain"
versions="${core#rocq-core.} ${compiler#ocaml-base-compiler.}"
if [ "$(rocq --print-version)" != "$versions" ]; then
  echo "Expected Rocq and OCaml versions $versions with $stdlib" >&2
  exit 1
fi

mkdir -p "$rocqdir/_build"
work=$(mktemp -d "$rocqdir/_build/dense.XXXXXX")
trap 'rm -rf "$work"' EXIT
cp "$src"/*.v "$work/"
cd "$work"
for unit in Game Coordinates RightLimits Forcing ShortReturn Tents Rival Criterion SharedError Audit; do
  rocq c -q -Q . Dense "$unit.v"
done
rocq check -silent -Q . Dense Dense.Audit
echo "Dense recognition kernel check passed."
