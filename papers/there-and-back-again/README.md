# There and Back Again

*Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle*

> Start at 1, repeatedly multiply by $3/2$, and halve whenever the product reaches or exceeds 2. Consider the two successive moves $9/8\to27/16\to81/64$. A strictly increasing scale can measure their combined advance correctly while measuring both individual advances incorrectly. Indeed, a nonlogarithmic scale can survive every comparison between successive halving endpoints.
>
> We construct a game in which the logarithm is recognized without the referee evaluating a logarithm. For a multiplier with irrational logarithmic stride, we prove that the logarithm is the unique rooted nondecreasing scale assigning its first advance to every checked move if and only if the starting positions of those moves are dense. On the $3/2$ walk, one bit of scheduling memory suffices to select returns that force this conclusion, provided the referee can certify that each constituent move paid its due.
>
> Following the arithmetic into continued fractions and Minkowski’s question-mark function, we distinguish the value of a computation from the information needed to continue it, establishing exact memory bounds for finite continuation problems. Back on the $3/2$ walk, the referee marks two halving arrivals and keeps listening. The reports eventually tell her at which of the two marks the affine scale of binary floating point differs more from the logarithm. With the second mark fixed at the third closing of G–H–H, the average number of further reports needed over successive such openings grows beyond every bound.

**[Read the paper (PDF)](THERE-AND-BACK-AGAIN.pdf)** · **[Explore the Lean proofs](../../formal/Arithmetic)** · [Markdown manuscript](THERE-AND-BACK-AGAIN.md)

Eve starts at 1, multiplies by $3/2$ at each step, and halves the result whenever it reaches 2 or more. Alice marks Eve’s positions on a circular scale. Dido keeps the length of Alice’s first advance and uses it to check later moves. When do those checks force Alice to use the logarithmic scale?

![On the walk from 9/8 through 27/16 to 81/64, the two rulers agree at the endpoints. Moving the middle mark shortens the first advance by exactly what it adds to the second.](figures/middle-mark.svg)

Both rulers give Dido the same total over these two moves. To distinguish them she needs to know where the middle mark fell. The paper proves a criterion for any multiplier with irrational base-two logarithm. Among rooted nondecreasing scales, the logarithm is the only one that pays the first advance on every checked move exactly when the starting positions of those moves are dense in $[1,2)$. [The two moves (§3.1)](THERE-AND-BACK-AGAIN.md#31-how-dido-checks-a-move) · [The recognition theorem in Lean](../../formal/Arithmetic/Recognition/DenseStarts.lean#L339)

## Cast and proofs

**Alice** fixes one rooted nondecreasing ruler for the recognition test. On her keyboard she reports whole semitones while Eve walks in pure fifths. At the arithmetic handoff she sees a positive-digit head of public sum $S$ and writes a fixed-width record before Dido names a continuation and a bit. In Appendix C she can extend a schedule with arbitrarily long strings of silences. [Keyboard calculation in §6.4](THERE-AND-BACK-AGAIN.md#64-two-observers-disagree-correctly) · [Lean recognition criterion](../../formal/Arithmetic/Recognition/DenseStarts.lean#L339) · [Exact handoff width](../../formal/Arithmetic/Continuation/FixedWidth.lean#L7) · [Schedule game](THERE-AND-BACK-AGAIN.md#appendix-c)

**Eve** supplies the wrap bit at each multiplication. On the three-halves walk she can call the return about to begin by toggling at witnessed halvings. In the schedule game she answers Alice by appending a run of calls one longer on each turn. Arbitrarily long runs reach every open arc at irrational stride. [Lean turn count](../../formal/Arithmetic/CarryClock.lean#L79) · [Alternate calls with settled payments](../../formal/Arithmetic/DenseReturns.lean#L63) · [Long-run criterion](../../formal/Arithmetic/CheckSchedules.lean#L40)

**Dido** has a fixed length of string. The circle encloses the greatest area. As referee she saves the first advance. Two endpoint marks and the wrap give a total. A controller rearmed at each arrival sends one bit about its constituent moves. In §6.5 she hears a different payment when Eve replays a rounded fifth exactly. At the head handoff she names a late query. At two bookmarked halvings she can pass a bound to the next listener. On the replay board she reads a counter only at the finish. [Geometric source in §1.1](THERE-AND-BACK-AGAIN.md#11-dido-buys-an-island) · [Lean settlement](../../formal/Arithmetic/MovePassage.lean#L154) · [Seven payments](THERE-AND-BACK-AGAIN.md#fourth-fifth) · [Handoff in §8.3](THERE-AND-BACK-AGAIN.md#83-find-the-exact-cost-of-the-handoff) · [Worked bookmark handoff](../../formal/Arithmetic/BookmarkTrace.lean#L66) · [Board replay in Rocq](../../clients/ReplayCounter.v#L33)

## From the paper to the proofs

The [shared guide to the library](../book/library.md#there-and-back-again-by-section) carries the former Appendix A, pairing the paper’s statements with their formal declarations and hypotheses. [Appendix B](THERE-AND-BACK-AGAIN.md#appendix-b-finite-certificates-and-worked-records) gives the finite calculations behind the examples. In [Appendix C](THERE-AND-BACK-AGAIN.md#appendix-c), Alice writes silences and Eve shows how to force a check in every open arc. The author's [acknowledgements](../book/acknowledgements.md) appear at the close of the book.

| Question in the paper | Where to check it |
| --- | --- |
| [§8.3. How many bits must Alice hand over so the receiver can answer Dido’s later query?](THERE-AND-BACK-AGAIN.md#83-find-the-exact-cost-of-the-handoff) | [With the public frame](../../formal/Arithmetic/Continuation/FixedWidth.lean#L7) · [With the stopped integer, then with division parity too](../../clients/README.md#what-does-dido-already-hold) |
| [§§10–11. Which moves must Dido check, and how can Eve select them?](THERE-AND-BACK-AGAIN.md#10-why-only-the-logarithm-remains) | [Dense starts characterize recognition](../../formal/Arithmetic/Recognition/DenseStarts.lean#L339) · [Checking returns called at alternate halvings](../../formal/Arithmetic/DenseReturns.lean#L63) |
| [§12. Can a later report decide which of two earlier marks had the larger error on Day’s scale?](THERE-AND-BACK-AGAIN.md#12-later-news-about-an-earlier-error) | [The fourth report decides the worked example](../../formal/Arithmetic/BookmarkTrace.lean#L66) · [Eventual comparison for any two bookmarks](../../formal/Arithmetic/HalvingBookmarks.lean#L400) |
| [§13.5. What must we keep for the next question?](THERE-AND-BACK-AGAIN.md#135-what-must-we-keep-for-the-next-question) | [Lean](../../formal/Arithmetic/ThreeMoveReplay.lean) · [Rocq](../../rocq/board/ThreeMoves.v) · [Try a pair of hidden marks in both](../../clients/README.md#try-your-own-drawing-for-135) |

For imports, version pins and small programs using either prover, see the [client guide and statement concordance](../../clients/README.md).

## Build the reading copy and referee packet

The [referee ZIP](there-and-back-again-referee.zip) includes the typeset paper, an HTML edition, both pinned proof libraries, the reviewer clients, the arithmetic checker and the separate finite-chain and fourth-report checks, and the declaration checks `CheckPaper.lean` and `CheckPaper.v`. Extract the whole archive before opening its PDF or `index.html`. Both editions link to local, line-numbered declarations. Open `library.html` for this paper’s excerpt from the shared guide, including the commands for both kernels. The separately distributed PDF has the same pages and links to the pinned proof sources on GitHub.

From the repository root, run `python3 papers/there-and-back-again/build_referee.py` to build the pair from the manuscript. Use Python 3.9 or later, Git, Pandoc, librsvg’s `rsvg-convert`, XeLaTeX with its standard table and math packages, and DejaVu Sans Mono. For a temporary build, `--output /tmp/landfall-review.zip` writes the ZIP and the standalone PDF in that directory. Adding `--html-only` builds the HTML and proof packet with Git and Pandoc.

## Supporting material

- [Claims, clients and pencil tests](audits/claim-review/REPORT.md) records the original audit. The [two readings of the revised body](audits/claim-review/evidence/repaired-body.md) give the readers’ calculations and the checks on the published packet.
- [Figures and teaching handouts](figures/README.md) accompany the worked examples.
- [Audit handoff](../../AUDIT-HANDOFF.md) records the experiments, their assumptions and their verification commands.
- [Landfall research plan](../../LANDFALL-LEAN-PLAN.md) traces the paper’s origins and its longer arithmetic question. [Open questions](../../OPEN-QUESTIONS.md) records what remains to be settled.
