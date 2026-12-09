# Which Way Is Out?

Eve runs a signed counter. Leave the ends of a numbered strip apart, then bring them together. Where do the same reports settle? The seven-page reading copy gives two readers a place to record their answers, a lamp to wire, and a slip to exchange. [Manuscript](WHICH-WAY-IS-OUT.md) · [Reading copy (PDF)](WHICH-WAY-IS-OUT.pdf)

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

The shared library guide gives the claim-by-claim correspondence. [The cutoff, exclusion of finite limits and the signed-end criterion](../book/library.md#the-peg-lamps)

The program-number trial applies the checked criterion `signed_end_iff` to each escaping tape. The proof that no procedure can return the correct end for every program is a paper reduction from diagonal halting. [Give Eve a program number](WHICH-WAY-IS-OUT.md#give-eve-a-program-number)

Both kernels also check the individual contacts in `ticks_three_to_five` at $r=3$. The proof for every later tick uses the counter rule. The returns to zero, the reciprocal tolerance witness and the two continuations of an arbitrary finite slip have written proofs in the manuscript. [Two changes of tape](WHICH-WAY-IS-OUT.md#change-eves-tape) · [Exchange the slips](WHICH-WAY-IS-OUT.md#exchange-the-slips)

Run the shared checker from the repository root with the pinned Lean and Rocq toolchains. It compiles both versions of `PegLamps` and replays them with `leanchecker` and `rocq check`. [Client guide](../../clients/README.md) · [Lean setup](../../README.md#reproduce-the-lean-passes) · [Rocq versions](../../rocq/toolchain)

~~~sh
sh clients/check.sh
~~~

## Build the reading copy

The print build uses Python 3, Pandoc, XeLaTeX and DejaVu Sans Mono. The drawings use `rsvg-convert`. From the repository root, run

~~~sh
python3 papers/which-way-is-out/build_paper.py
~~~

The builder reads the adjacent Markdown and two SVGs and writes the PDF beside them. [Builder](build_paper.py) · [Strip and hoop](boards.svg) · [Lamp wiring](lamps.svg)
