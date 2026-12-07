#!/bin/sh
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
repo=$(CDPATH='' cd "$src/../.." && pwd)
IFS=, read -r compiler core stdlib < "$repo/rocq/toolchain"
if [ "$(rocq --print-version)" != "${core#rocq-core.} ${compiler#ocaml-base-compiler.}" ] ||
   [ "$(ocamlc -version)" != "${compiler#ocaml-base-compiler.}" ]; then
  echo "Expected $core, $stdlib and $compiler" >&2
  exit 1
fi
build="$repo/rocq/_build"
mkdir -p "$build"
work=$(mktemp -d "$build/root-cut.XXXXXX")
trap 'rm -rf "$work"' EXIT

cp "$src"/*.v "$src/bench.ml" "$work/"
cd "$work"
for unit in Root Prices Circuit StageCheck Audit Extract; do
  rocq c -q -Q . RootCut "$unit.v"
done
rocq check -silent -Q . RootCut RootCut.Audit RootCut.Extract
ocamlc -o root-cut root_net.mli root_net.ml bench.ml
./root-cut
printf '1\n' | ./root-cut 6 > trace
diff -u - trace <<'EXPECTED'
edge q=2 accept=1 gt=0 eq=1
d=1 bit=1
EXPECTED
for a in 4 5; do
  printf '0\n1\n' | ./root-cut --two-digits "$a"
done > two_traces
diff -u - two_traces <<'EXPECTED'
edge q=2 accept=1 gt=0 eq=0
full record r=0
d=0 bit=0 q=4
from full record r=0 gt=0 eq=0
d=1 bit=0 q=8
edge q=2 accept=1 gt=0 eq=0
full record r=1
d=0 bit=0 q=4
from full record r=4 gt=0 eq=1
d=1 bit=1 q=9
EXPECTED

cd "$repo/formal"
lake build Arithmetic.SquareCarry Mathlib.Data.Nat.Sqrt Mathlib.Data.Nat.Log Mathlib.Data.Fintype.Card
lake env lean -DwarningAsError=true -R "$src" -o "$work/RootCut.olean" "$src/RootCut.lean"
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  leanchecker -v RootCut Arithmetic.SquareCarry
  lean -DwarningAsError=true --run "$2/CarryRun.lean"
' sh "$work" "$src"

mv "$work/root-cut" "$build/root-cut"
echo "Root-cut checks passed."
