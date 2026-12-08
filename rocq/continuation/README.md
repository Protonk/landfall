# The bookmark and continuation handoffs

From the repository root with the [Rocq toolchain](../toolchain) and the
[pinned Lean project](../../README.md#reproduce-the-lean-passes), run

```sh
sh rocq/continuation/check.sh 'brass peg' 'blue ribbon'
```

This command runs the original bookmark build, the cross-prover example,
and a fresh build, assumption audit and kernel replay of the continuation
development. Both occurrence names are command-line inputs.

## A bookmark record crosses provers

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
halvings. [Lean verdict](../../formal/Arithmetic/Bookmarks/Receiver.lean#L55) · [Rocq verdict](../Receiver.v)

## What a later question can distinguish

The heads `[2]` and `[1,1]` act by `1/2 − t/4` and `1/2 + t/4`.
Stopping gives both the scaled integer 4. Appending digit 2 sets the tail to
`1/2` and gives 3 and 5. Asking for bit 2, with bit 0 least significant,
returns false and true. Both spellings of the original head are legal.
[Paper, §8.3](../../papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#83-find-the-exact-cost-of-the-handoff) · [Arithmetic checks](Examples.v)

**Protocol.** The public sum is `S ≥ 1`. Alice receives any list of positive
digits summing to `S` and commits exactly `b` bits. Dido then sends the
selector and unsigned index. The receiver sees the record and that query in
the public frame. It must return bit `j` of `K = 2^(S+1) H_head(t)` for
either allowed tail. An index has `floor(log₂(S+1))+1` wires. Padded
indices above `S+1` read zero. The domain includes every head of the given
sum, independently of its occurrence on Eve’s walk. [Interface and correctness](Handoff.v)

| Kernel-checked claim | Rocq | Lean |
| --- | --- | --- |
| Each digit applies `(2−t)/2^a`. The scaled evaluator computes the exact integer for either tail. | [`scaled_action`, `padded_bit`](HeadAction.v) | [`scaled_eq`, `answer_spec`](../../formal/Arithmetic/Continuation/ScaledAction.lean#L28) · [`unused_index`](../../formal/Arithmetic/Continuation/Frame.lean) |
| All cut patterns give positive heads, and both conversions round-trip. | [`digits_legal`, `digits_cuts`, `cuts_digits`](GapQueries.v) | [`cuts_blocks`, `blocks_cuts`, `digit_sum`](../../formal/Arithmetic/Continuation/Frame.lean#L33) |
| A computable digit-2 query separates any distinct masks of equal length. | [`appended_injective`, `highest_differing_bit_separates`](GapQueries.v) | [`first_differing_gap_separates`](../../formal/Arithmetic/Continuation/FirstGap.lean#L204) |
| The minimum fixed width is `S−1`, including zero at sum one. | [`exact_cost`](Handoff.v) · [sum one](Examples.v) | [`exact_cost`](../../formal/Arithmetic/Continuation/FixedWidth.lean) |

For a tail head of sum `s`, write `F = 2^(s+1)`. Its digit-2 result `v`
satisfies `0 < v < F`. Prepending an uncut gap lengthens the first digit
and leaves the scaled integer at `v`. A cut prepends digit 1 and gives
`2F−v > F`. Equality of two integers therefore recovers the first gap,
then the tail by induction. Rocq chooses the highest set bit of the XOR of
the two different integers. Lean locates a separating bit from the first
differing gap using the parity of the gaps through it. For masks `01` and
`10` in left-to-right order, the digit-2 integers are 5 and 13. Their bit
2 agrees and bit 3 distinguishes them. [Highest differing bit](GapQueries.v) · [Lean orientation check](../../formal/Arithmetic/PrefixParity.lean#L8)

Any correct fixed record must distinguish all `2^(S−1)` masks. Sending the
gaps attains the bound for every later query. The checker prints assumptions
for the arithmetic, separator and cost results. These continuation results
are closed under the global context. The cross-prover file transfer exercises
the writer, parser and extracted code on the worked pair. [Assumption audit](Audit.v) · [Clean check](check.sh)

For fixed `S`, two heads count as the same state exactly when every permitted
later question gets the same bit from both. In this frame that happens
exactly when the received digit lists are identical. [`same_answers`](Handoff.v)
