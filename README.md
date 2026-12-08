# There and Back Again

*Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle*

> Start at 1, repeatedly multiply by $3/2$, and halve whenever the product reaches or exceeds 2. Consider the two successive moves $9/8\to27/16\to81/64$. A strictly increasing scale can measure their combined advance correctly while measuring both individual advances incorrectly. Indeed, a nonlogarithmic scale can survive every comparison between successive halving endpoints.
>
> We construct a game in which the logarithm is recognized without the referee evaluating a logarithm. For a multiplier with irrational logarithmic stride, we prove that the logarithm is the unique rooted nondecreasing scale assigning its first advance to every checked move if and only if the starting positions of those moves are dense. On the $3/2$ walk, one bit of scheduling memory suffices to select returns that force this conclusion, provided the referee can certify that each constituent move paid its due.
>
> Following the arithmetic into continued fractions and Minkowski’s question-mark function, we distinguish the value of a computation from the information needed to continue it, establishing exact memory bounds for finite continuation problems. Back on the $3/2$ walk, the referee marks two halving arrivals and keeps listening. The reports eventually tell her at which of the two marks the affine scale of binary floating point differs more from the logarithm. With the second mark fixed at the third closing of G–H–H, the average number of further reports needed over successive such openings grows beyond every bound.

**[Read the paper (PDF)](paper/THERE-AND-BACK-AGAIN.pdf)** · **[Explore the Lean proofs](formal/Arithmetic)** · [Markdown manuscript](paper/THERE-AND-BACK-AGAIN.md)

Eve starts at 1, multiplies by $3/2$ at each step, and halves the result whenever it reaches 2 or more. Alice marks Eve’s positions on a circular scale. Dido keeps the length of Alice’s first advance and uses it to check later moves. When do those checks force Alice to use the logarithmic scale?

![On the walk from 9/8 through 27/16 to 81/64, the two rulers agree at the endpoints. Moving the middle mark shortens the first advance by exactly what it adds to the second.](figures/middle-mark.svg)

Both rulers give Dido the same total over these two moves. To distinguish them she needs to know where the middle mark fell. The paper proves a criterion for any multiplier with irrational base-two logarithm. Among rooted nondecreasing scales, the logarithm is the only one that pays the first advance on every checked move exactly when the starting positions of those moves are dense in $[1,2)$. [The two moves (§3.1)](paper/THERE-AND-BACK-AGAIN.md#31-how-dido-checks-a-move) · [The recognition theorem in Lean](formal/Arithmetic/Recognition/DenseStarts.lean#L339)

## From the paper to the proofs

[Appendix A](paper/THERE-AND-BACK-AGAIN.md#appendix-a-statements-and-their-formal-counterparts) pairs the paper’s statements with their formal declarations and spells out the hypotheses. [Appendix B](paper/THERE-AND-BACK-AGAIN.md#appendix-b-finite-certificates-and-worked-records) gives the finite calculations behind the examples. In [Appendix C](paper/THERE-AND-BACK-AGAIN.md#appendix-c), Alice writes silences and Eve shows how to force a check in every open arc.

| Question in the paper | Where to check it |
| --- | --- |
| [§8.3. How many bits must Alice hand over so the receiver can answer Dido’s later query?](paper/THERE-AND-BACK-AGAIN.md#83-find-the-exact-cost-of-the-handoff) | [Exact fixed-width handoff cost](formal/Arithmetic/Continuation/FixedWidth.lean#L7) |
| [§§10–11. Which moves must Dido check, and how can Eve select them?](paper/THERE-AND-BACK-AGAIN.md#10-why-only-the-logarithm-remains) | [Dense starts characterize recognition](formal/Arithmetic/Recognition/DenseStarts.lean#L339) · [Checking returns called at alternate halvings](formal/Arithmetic/DenseReturns.lean#L63) |
| [§12. Can a later report decide which of two earlier marks had the larger error on Day’s scale?](paper/THERE-AND-BACK-AGAIN.md#12-later-news-about-an-earlier-error) | [The fourth report decides the worked example](formal/Arithmetic/BookmarkTrace.lean#L66) · [Eventual comparison for any two bookmarks](formal/Arithmetic/HalvingBookmarks.lean#L395) |
| [§13.5. What must we keep for the next question?](paper/THERE-AND-BACK-AGAIN.md#135-what-must-we-keep-for-the-next-question) | [Lean](formal/Arithmetic/ThreeMoveReplay.lean) · [Rocq](rocq/board/ThreeMoves.v) · [Try a pair of hidden marks in both](clients/README.md#try-your-own-drawing-for-135) |

For imports, version pins and small programs using either prover, see the [client guide and statement concordance](clients/README.md).

## Reproduce the Lean passes

The Lean project lives in `formal/`, with its toolchain and dependencies pinned. From the repository root, with Git and Elan installed, run the following commands. The build compiles the library, the audit prints declaration types and axioms, and the kernel checker replays the proofs. [Library imports](formal/Arithmetic.lean) · [Declaration audit](formal/Audit.lean)

```sh
cd formal
ulimit -n 16384
export LEAN_NUM_THREADS=3
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base \
  Mathlib.Tactic.Positivity Mathlib.NumberTheory.Real.Irrational \
  Mathlib.Order.PiLex Mathlib.SetTheory.Ordinal.Arithmetic \
  Mathlib.MeasureTheory.Measure.Dirac \
  Mathlib.MeasureTheory.Constructions.BorelSpace.Real \
  Mathlib.Topology.Instances.AddCircle.Real Mathlib.Data.PNat.Prime \
  Mathlib.Topology.Algebra.Group.SubmonoidClosure \
  Mathlib.Topology.Instances.AddCircle.DenseSubgroup \
  Mathlib.Algebra.Order.Floor.Semifield Mathlib.Analysis.Normed.Group.AddCircle
lake build
lake env lean Audit.lean
lake env leanchecker -v Arithmetic
```

The [referee ZIP](paper/there-and-back-again-referee.zip) includes the typeset paper, an HTML edition, both pinned proof libraries, the reviewer clients, the arithmetic checker and the separate finite-chain and fourth-report checks, and the declaration checks `CheckPaper.lean` and `CheckPaper.v`. Extract the whole archive before opening its PDF or `index.html`. Both editions link to local, line-numbered declarations. Appendix A gives the commands for both kernels. The separately distributed PDF has the same pages and links to the pinned source on GitHub.

Run `python3 paper/build_referee.py` to build the pair from the manuscript. Use Python 3.9 or later, Git, Pandoc, librsvg’s `rsvg-convert`, XeLaTeX with its standard table and math packages, and DejaVu Sans Mono. For a temporary build, `--output /tmp/landfall-review.zip` writes the ZIP and the standalone PDF in that directory. Adding `--html-only` builds the HTML and proof packet with Git and Pandoc.

## Supporting material

- [Claims, clients and pencil tests](audits/claim-review/REPORT.md) records the original audit. The [two readings of the revised body](audits/claim-review/evidence/repaired-body.md) give the readers’ calculations and the checks on the published packet.
- [Figures and teaching handouts](figures/README.md) accompany the worked examples.
- [Audit handoff](AUDIT-HANDOFF.md) records the experiments, their assumptions and their verification commands.
- [Landfall research plan](LANDFALL-LEAN-PLAN.md) traces the paper’s origins and its longer arithmetic question. [Open questions](OPEN-QUESTIONS.md) records what remains to be settled.
