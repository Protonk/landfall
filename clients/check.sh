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
paired_clients="HeadAtFour CompleteRecord OpaqueAfterH WrongAtFiveFourths ReplayCounter"
for unit in $paired_clients; do
  cp "$src/$unit.lean" "$src/$unit.v" "$work/client/"
done
return_clients="OpeningStride ContinuationInspection CalledMoves TagAgreement"
for unit in $return_clients; do
  cp "$src/return/$unit.lean" "$src/return/$unit.v" "$work/client/"
done
cp "$src/footprints/SevenSlips.lean" "$src/footprints/SevenSlips.v" "$work/client/"
cp "$src/what-must-be-put-right/RepairOrders.lean" "$src/what-must-be-put-right/RepairOrders.v" "$work/client/"
cp "$src/which-way-is-out/PegLamps.lean" "$src/which-way-is-out/PegLamps.v" "$work/client/"
cp "$src/when-to-tack/HoopOrders.lean" "$src/when-to-tack/HoopOrders.v" "$work/client/"
client_units="$paired_clients BoardQueries $return_clients SevenSlips RepairOrders PegLamps HoopOrders"
cd "$work/client"
set --
for unit in $client_units; do
  rocq c -q -Q "$work/library" '' -Q "$work/client" Client "$work/client/$unit.v"
  set -- "$@" "Client.$unit"
done
rocq check -silent -Q "$work/library" '' -Q "$work/client" Client "$@"

cp "$src/optimal-recovery/DidosNumber.lean" "$work/client/"
lean_units="$client_units DidosNumber"
cd "$repo/formal"
lake build Arithmetic.Continuation.CompleteRecord Arithmetic.Continuation.FixedWidth Arithmetic.Bookmarks.Receiver \
  Arithmetic.Recognition.OrderedHops Arithmetic.ThreeMoveReplay \
  Arithmetic.BookmarkTrace Arithmetic.CarryRateDigits Arithmetic.ContinuationMenu \
  Arithmetic.ChangeEvaluation Arithmetic.CarryCellMidpoint Arithmetic.DenseReturns Arithmetic.SilentPassage \
  Arithmetic.NativeRank
for unit in $lean_units; do
  LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true \
    -R "$work/client" -o "$work/$unit.olean" "$work/client/$unit.lean"
done
lake env sh -ec 'export LEAN_PATH="$1:$LEAN_PATH"; shift; leanchecker -v "$@"' sh "$work" $lean_units
