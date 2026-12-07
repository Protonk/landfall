#!/bin/sh
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd)
IFS=, read -r compiler core stdlib < "$src/toolchain"
ocaml_version=${compiler#ocaml-base-compiler.}
rocq_version=${core#rocq-core.}
if [ "$(rocq --print-version)" != "$rocq_version $ocaml_version" ] ||
   [ "$(ocamlc -version)" != "$ocaml_version" ]; then
  echo "Expected Rocq $rocq_version and OCaml $ocaml_version with $stdlib" >&2
  exit 1
fi

mkdir -p "$src/_build"
build=$(mktemp -d "$src/_build/check.XXXXXX")
trap 'rm -rf "$build"' EXIT
cp "$src"/*.v "$src/driver.ml" "$build/"
cd "$build"
for unit in Receiver Rooted LogBounds Soundness Trace Audit Extract; do
  rocq c -q -Q . Bookmark "$unit.v"
done
rocq check -silent -Q . Bookmark Bookmark.Audit Bookmark.Extract
echo "Kernel check passed."
ocamlc -o bookmark receiver.mli receiver.ml driver.ml

./bookmark save handoff opening 'GHH closing' G H H > actual
./bookmark resume handoff H >> actual
diff -u - actual <<'EXPECTED'
G H H | x [4/3, 3/2) | log [19/256, 5/64) | undecided
H (saved log) | x [4/3, 1024/729) | log [19/256, 5/64) | opening
H (one more split) | x [4/3, 1024/729) | log [19/256, 39/512) | opening
EXPECTED
cat actual
mv bookmark handoff receiver.ml receiver.mli "$src/_build/"
