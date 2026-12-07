#!/bin/sh
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
repo=$(CDPATH='' cd "$src/../.." && pwd)
case "$#" in
  0) mode=example ;;
  1) [ "$1" = live ] || { echo "usage: sh check.sh [live]" >&2; exit 2; }; mode=live ;;
  *) echo "usage: sh check.sh [live]" >&2; exit 2 ;;
esac
IFS=, read -r compiler core stdlib < "$repo/rocq/toolchain"
if [ "$(rocq --print-version)" != "${core#rocq-core.} ${compiler#ocaml-base-compiler.}" ] ||
   [ "$(ocamlc -version)" != "${compiler#ocaml-base-compiler.}" ]; then
  echo "Expected $core, $stdlib and $compiler" >&2
  exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/landfall-open-future.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir bookmark head future
for unit in Receiver Rooted LogBounds Soundness Trace; do
  cp "$repo/rocq/$unit.v" bookmark/
  rocq c -q -Q bookmark Bookmark "bookmark/$unit.v"
done
cp "$repo/rocq/continuation/HeadAction.v" head/
rocq c -q -Q head Continuation head/HeadAction.v
cp "$src"/*.v future/
compile() { rocq c -q -Q bookmark Bookmark -Q head Continuation -Q future OpenFuture "future/$1.v"; }
for unit in Controls Interference Knowledge Return; do compile "$unit"; done
compile Audit > assumptions
compile Extract
rocq check -silent -Q bookmark Bookmark -Q head Continuation -Q future OpenFuture \
  OpenFuture.Audit OpenFuture.Extract
echo "Kernel replay passed."
awk '/^Closed under the global context$/ {closed++; next} {print} END {print closed " closed declarations in the audit."}' assumptions

cp "$src/apparatus.mli" "$src/apparatus.ml" "$src/episode.ml" .
ocamlc -o episode model.mli model.ml apparatus.mli apparatus.ml episode.ml
if [ "$mode" = live ]; then ./episode live; else printf 'read\n' | ./episode observer; fi
./episode verifier
