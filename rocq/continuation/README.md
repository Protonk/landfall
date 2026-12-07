# Lean hands the bookmarks to Rocq

From the repository root with the [Rocq toolchain](../toolchain) and the
[pinned Lean project](../../README.md#reproduce-the-lean-passes), run

```sh
sh rocq/continuation/check.sh 'brass peg' 'blue ribbon'
```

Lean folds G–H–H, selects the closing, checks that its verdict is undecided,
writes both supplied names and the calculated fields, and exits. The extracted
Rocq receiver reads that file, confirms the undecided verdict, and hears H.
The check expects the supplied first name both before and after the ninth log
split. The successor receives the file and the new tag. [Lean writer](WriteBookmark.lean) · [Process test](check.sh)

Lean stores reduced rational edges `lo, hi`. The writer takes `d` from
the reduced width `hi − lo = 1/d` and checks that `k = lo*d` is integral
and `hi*d = k+1`. Here `[19/256, 5/64)` becomes Rocq’s slot 19 and
denominator 256. This is an executable interoperability test for one
witnessed pair. Its frozen factor is 243/256. Selecting immediately at join
would give `b = 1` and log lower edge zero. Lean’s first separation test
then accepts equality and selects the second handle. Rocq waits. This
zero-report selection falls outside the comparison of two distinct witnessed
halvings. [Lean verdict](../../formal/Arithmetic/BookmarkReceiver.lean#L54) · [Rocq verdict](../Receiver.v)
