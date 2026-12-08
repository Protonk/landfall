# Which Number Should Dido Send?

Dido has twelve carry bits and may send one exact rational. The first page gives you the tape and time to choose a number. [Reading copy (PDF)](WHICH-NUMBER-SHOULD-DIDO-SEND.pdf) · [Manuscript](WHICH-NUMBER-SHOULD-DIDO-SEND.md)

## Cast and proofs

**Alice** installs one rooted nondecreasing ruler for the payment trial. The logarithm and a strictly increasing bend issue the same calibration, H and endpoint readings. The bend moves the silent middle mark, making one payment short by exactly the other's excess. [Lean two-ruler record](../../formal/Arithmetic/SilentPassage.lean#L96) · [Endpoint judge](../../clients/optimal-recovery/DidosNumber.lean#L83)

**Eve** supplies twelve carries from one fixed multiplier. In the estimate proof a generating rate witnesses that the tape is possible. Dido's input is the tape. When the paper discloses $m=3/2$ for the payment trial, Eve's move into the silent arrival still produces no public ruler reading. [Lean tape and bounds](../../formal/Arithmetic/CellMidpoint.lean#L811) · [Known-multiplier return](../../formal/Arithmetic/ConsecutiveCopies.lean#L167)

**Dido** sends $71/120$ for least worst-case rate error, or $10/17$ to survive either next informative carry under the closed residual test. The midpoint's recipient recovers the edges. With the clock covered, the same next zero can require different updates. Later Dido signs for each of two moves when the total is exact and the controller's bit is true. The controller privately held each actual arrival. [Lean estimate](../../clients/optimal-recovery/DidosNumber.lean#L9) · [Survival test](../../formal/Arithmetic/CellMidpoint.lean#L301) · [Clock collision](../../clients/optimal-recovery/DidosNumber.lean#L57) · [Two checked moves](../../clients/optimal-recovery/DidosNumber.lean#L97)

## Build the paper

From the repository root, with Pandoc and the Python package `typst` installed, run

```sh
python3 papers/optimal-recovery/build_paper.py
```

The builder reads the Markdown beside it and writes the PDF there, using Typst’s bundled fonts. The reading copy was built with Pandoc 3.12.1 and `typst==0.15.2`. To reproduce the standalone build from the repository root, copy just the two inputs to an empty directory.

```sh
copy=$(mktemp -d)
cp papers/optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.md papers/optimal-recovery/build_paper.py "$copy"
(cd "$copy" && python3 build_paper.py)
cmp "$copy/WHICH-NUMBER-SHOULD-DIDO-SEND.pdf" papers/optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.pdf
```

## Read the client

The [typed client](../../clients/optimal-recovery/DidosNumber.lean) uses the public Lean library at [the fetched base](https://github.com/Protonk/landfall/commit/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c). The generating rate in the correctness proofs witnesses that the stream is valid.

| What the recipient gets | What she can do | Public declaration |
| --- | --- | --- |
| Carries through a positive tick on a valid stream | Score an estimate against every real rate reproducing the counts. The midpoint alone attains the half-width. | [midpoint_forced](../../formal/Arithmetic/CarryCellMidpoint.lean#L55) |
| The current midpoint as an exact reduced fraction | Recover both endpoints as four integers. | [decodeCell_midpoint_read](../../formal/Arithmetic/CarryCellMidpoint.lean#L23) |
| The exact midpoint, the positive elapsed tick and subsequent carries on a valid stream | Recover the same half-open set of rates as a receiver who kept listening from tick one. | [follow_midpoint](../../formal/Arithmetic/CarryCellMidpoint.lean#L102) |

On the three-halves walk, the [clockless collision](../../clients/optimal-recovery/DidosNumber.lean#L57) compares two genuine prefixes even after the receiver gets the next bit. The [endpoint judge](../../clients/optimal-recovery/DidosNumber.lean#L83) faces the same obstruction on two installed rulers. The [arrival controller](../../clients/optimal-recovery/DidosNumber.lean#L97) supplies one public bit with private witnesses for its contacts. [Coordination note](../coordination/what-crosses-the-handoff.md)

## Check the proofs

From the repository root, use the [pinned Lean setup](../../README.md#reproduce-the-lean-passes) and [Rocq toolchain](../../rocq/toolchain). The shared command compiles and kernel-checks the clients. Its Rocq library check includes the [right-limit proof](../../rocq/dense/Forcing.v#L56). The second command replays the Lean modules used in the argument.

```sh
sh clients/check.sh
(cd formal && lake env leanchecker -v Arithmetic.CarryClock Arithmetic.SternBrocot \
  Arithmetic.MinimaxReport Arithmetic.CarryCells Arithmetic.CellMidpoint \
  Arithmetic.CarryCellMidpoint Arithmetic.ConsecutiveCopies Arithmetic.MovePassage \
  Arithmetic.SilentPassage Arithmetic.Recognition.OrderedHops Arithmetic.Recognition.DenseStarts)
```
