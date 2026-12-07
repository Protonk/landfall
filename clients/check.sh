#!/bin/sh
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
repo=$(dirname "$src")
if [ "$#" -gt 1 ]; then
  echo "usage: sh clients/check.sh [DRAWINGS.tsv]" >&2
  exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/landfall-clients.XXXXXX")
trap 'rm -rf "$work"' EXIT
sh "$repo/rocq/build-library.sh" "$work/library"
mkdir "$work/client"
python3 "$src/board_queries.py" "${1:-$src/three-move-drawings.tsv}" "$work/client"
for unit in HeadAtFour OpaqueAfterH WrongAtFiveFourths; do
  cp "$src/$unit.lean" "$src/$unit.v" "$work/client/"
done
for unit in HeadAtFour OpaqueAfterH WrongAtFiveFourths BoardQueries; do
  rocq c -q -Q "$work/library" '' -Q "$work/client" Client "$work/client/$unit.v"
done
rocq check -silent -Q "$work/library" '' -Q "$work/client" Client \
  Client.HeadAtFour Client.OpaqueAfterH Client.WrongAtFiveFourths Client.BoardQueries

cd "$repo/formal"
lake build Arithmetic.Continuation.FixedWidth Arithmetic.Bookmarks.Receiver Arithmetic.Recognition.OrderedHops Arithmetic.ThreeMoveReplay
for unit in HeadAtFour OpaqueAfterH WrongAtFiveFourths BoardQueries; do
  lake env lean -DwarningAsError=true -R "$work/client" -o "$work/$unit.olean" "$work/client/$unit.lean"
done
lake env sh -ec 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker -v HeadAtFour OpaqueAfterH WrongAtFiveFourths BoardQueries' sh "$work"
