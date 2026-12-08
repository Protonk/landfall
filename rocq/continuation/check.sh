#!/bin/sh
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
rocqdir=$(dirname "$src")
first=${1-"brass peg $$"}
second=${2-"blue ribbon $$"}
sh "$rocqdir/check.sh"
work=$(mktemp -d "$rocqdir/_build/continuation.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$rocqdir/../formal"
lake build Arithmetic.Bookmarks.Receiver
lake env lean --run "$src/WriteBookmark.lean" "$work/handoff" "$first" "$second"
cd "$work"
"$rocqdir/_build/bookmark" inspect handoff > actual
"$rocqdir/_build/bookmark" resume handoff H >> actual
diff -u - actual <<EXPECTED
restored | x [4/3, 3/2) | log [19/256, 5/64) | undecided
H (saved log) | x [4/3, 1024/729) | log [19/256, 5/64) | $first
H (one more split) | x [4/3, 1024/729) | log [19/256, 39/512) | $first
EXPECTED
cat actual

cp "$src"/*.v .
for unit in HeadAction GapQueries Handoff CompleteRecord Examples Audit; do
  rocq c -q -Q . Continuation "$unit.v"
done
rocq check -silent -Q . Continuation Continuation.Audit
echo "Continuation kernel check passed."
