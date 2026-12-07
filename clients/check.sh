#!/bin/sh
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
repo=$(dirname "$src")
work=$(mktemp -d "${TMPDIR:-/tmp}/landfall-clients.XXXXXX")
trap 'rm -rf "$work"' EXIT
sh "$repo/rocq/build-library.sh" "$work/library"
mkdir "$work/client"
for unit in HeadAtFour OpaqueAfterH WrongAtFiveFourths; do
  cp "$src/$unit.v" "$work/client/"
  rocq c -q -Q "$work/library" '' -Q "$work/client" Client "$work/client/$unit.v"
done
rocq check -silent -Q "$work/library" '' -Q "$work/client" Client \
  Client.HeadAtFour Client.OpaqueAfterH Client.WrongAtFiveFourths

cd "$repo/formal"
lake build Arithmetic.Continuation.FixedWidth Arithmetic.Bookmarks.Receiver Arithmetic.Recognition.OrderedHops
for unit in HeadAtFour OpaqueAfterH WrongAtFiveFourths; do
  lake env lean -DwarningAsError=true -R "$src" -o "$work/$unit.olean" "$src/$unit.lean"
done
lake env sh -ec 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker -v HeadAtFour OpaqueAfterH WrongAtFiveFourths' sh "$work"
