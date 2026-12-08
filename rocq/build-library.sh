#!/bin/sh
# Build the importable modules under one logical root. Keep the .vo files
# and matching sources together so downstream rocq c and rocq check agree.
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
if [ "$#" != 1 ]; then
  echo "usage: sh rocq/build-library.sh NEW_DIRECTORY" >&2
  exit 2
fi
IFS=, read -r compiler core stdlib < "$src/toolchain"
if [ "$(rocq --print-version)" != "${core#rocq-core.} ${compiler#ocaml-base-compiler.}" ]; then
  echo "Expected $core, $compiler and $stdlib" >&2
  exit 1
fi
mkdir "$1"
out=$(CDPATH='' cd "$1" && pwd)
cd "$out"

compile() {
  source_dir=$1
  logical=$2
  shift 2
  mkdir "$logical"
  for unit do
    cp "$source_dir/$unit.v" "$logical/"
    rocq c -q -Q . '' "$logical/$unit.v"
  done
}
compile "$src" Bookmark Receiver Rooted LogBounds Soundness
compile "$src/continuation" Continuation HeadAction GapQueries Handoff CompleteRecord
compile "$src/dense" Dense Game Coordinates RightLimits Forcing ShortReturn Tents Rival Criterion
compile "$src/board" Board ThreeMoves
rocq check -silent -Q . '' Bookmark.Soundness Continuation.Handoff Continuation.CompleteRecord Dense.Criterion Board.ThreeMoves
