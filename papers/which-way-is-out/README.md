# Which Way Is Out?

Eve runs a signed counter. Leave the ends of a numbered strip apart, then bring them together. Where do the same reports settle? The six-page reading copy gives two readers a place to record their answers, a lamp to wire, and a slip to exchange. [Manuscript](WHICH-WAY-IS-OUT.md) · [Reading copy (PDF)](WHICH-WAY-IS-OUT.pdf)

## Run the lamps

From the repository root, use Python 3 to print the six ticks from the wiring trial. Each row gives the tick, Eve’s exact report, the two strict comparisons, and their OR. A lit lamp prints 1. Change the peg radius or start listening at any positive tick. [Runnable client](../../clients/which-way-is-out/lamps.py)

~~~sh
python3 clients/which-way-is-out/lamps.py
python3 clients/which-way-is-out/lamps.py home --radius 1 --start 1001 --ticks 2
python3 clients/which-way-is-out/lamps.py opening --radius 4 --start 4 --ticks 2
python3 clients/which-way-is-out/lamps.py reciprocal --start 4 --ticks 2
~~~

In the first run the left lamp lights at four and the right at five. In the home trial the report drops from $501$ to zero. Compare the *report* columns of the last two runs. When the original first clears the pegs at $-4,4$, its reciprocal first fits strictly inside $(-1/4,1/4)$. All of these runs print finite traces.

## What the kernels check

Both clients take real-valued tapes on natural-number ticks. Every cutoff is positive, so tick one opens the run. For a nonnegative integer $r$, `beyond` compares a report with the peg on a specified side. `Outside` joins those tests with OR. `Escapes` asks for an eventually lit OR at every radius. `AtEnd` fixes one side for all radii. `AtFinite` asks for eventual membership in every open interval of positive radius about the proposed label. The manuscript explains why the pegs give a neighborhood test at each end and at the seam. [Lean definitions](../../clients/which-way-is-out/PegLamps.lean#L7) · [Rocq definitions](../../clients/which-way-is-out/PegLamps.v#L4)

| Statement in both clients | Inputs and conclusion |
| --- | --- |
| `opening_threshold`, `opening_witness`, `opening_escapes` | On the opening tape, for every $r$ and tick $t$, the OR lights exactly when $r<t$. Hence $r+1$ is the first lit tick and works for the entire tail, including when $r=0$. [Lean](../../clients/which-way-is-out/PegLamps.lean#L55) · [Rocq](../../clients/which-way-is-out/PegLamps.v#L51) |
| `opening_late_pair`, `opening_no_signed_end` | For any pegs and proposed cutoff $N$, a later tick lights the left lamp and the next lights the right. Either choice of a signed end fails on this tape. [Lean](../../clients/which-way-is-out/PegLamps.lean#L74) · [Rocq](../../clients/which-way-is-out/PegLamps.v#L75) |
| `escape_excludes_finite` | Supply escape and any finite label $a$. The proof puts its radius-one interval between integer pegs and rules out convergence to $a$. Lean uses `exists_nat_gt` at $\lvert a\rvert+1$. Rocq uses `INR_archimed` with positive step one and the same bound. [Lean](../../clients/which-way-is-out/PegLamps.lean#L45) · [Rocq](../../clients/which-way-is-out/PegLamps.v#L38) |
| `signed_end_iff` | Fix a side and supply escape for a real tape. Convergence to that end is equivalent to eventual strict positivity for the right side or eventual strict negativity for the left. The converse takes the later of the cutoff for the sign and the cutoff for the OR at the requested radius. [Lean](../../clients/which-way-is-out/PegLamps.lean#L35) · [Rocq](../../clients/which-way-is-out/PegLamps.v#L28) |

Both kernels also check the individual contacts in `ticks_three_to_five` at $r=3$. The proof for every later tick uses the counter rule. The returns to zero, the reciprocal tolerance witness and the two continuations of an arbitrary finite slip have written proofs in the manuscript. [Two changes of tape](WHICH-WAY-IS-OUT.md#change-eves-tape) · [Exchange the slips](WHICH-WAY-IS-OUT.md#exchange-the-slips)

Run the shared checker from the repository root with the pinned Lean and Rocq toolchains. It compiles both versions of `PegLamps` and replays them with `leanchecker` and `rocq check`. [Client guide](../../clients/README.md) · [Lean setup](../../README.md#reproduce-the-lean-passes) · [Rocq versions](../../rocq/toolchain)

~~~sh
sh clients/check.sh
~~~

## Build the reading copy

With Pandoc on PATH and the Python package `typst` installed, run this command from the repository root.

~~~sh
python3 papers/which-way-is-out/build_paper.py
~~~

The builder reads the adjacent Markdown and two SVGs and writes the PDF beside them. The reading copy uses Pandoc 3.12.1, `typst==0.15.2` and its bundled fonts. [Builder](build_paper.py) · [Strip and hoop](boards.svg) · [Lamp wiring](lamps.svg)
