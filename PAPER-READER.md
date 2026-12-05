# What the reader can do at the board

A proposed reader brief for *There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle*.

## The reader’s three prerequisites

If you have been lost in a tree and found your way back, you know horizontal movement is expensive. Once you have followed one irrationality proof closely enough to remember the moment it snapped shut, you know what "never" means. When you feel two clocks disagree — music against a metronome, jet lag, any moment where time is out of phase — you know lineal correction is not as easy as it seems. [Adapted from the opening of *Landfall*](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L32)

**Where to begin.** A reader who brings those experiences can be made ready. Work through the fraction multiplications, comparisons of powers of two, and clockwise counts on the hoop as they arise. Introduce the logarithm when the reader has a reason to measure a turn. By the last page, they should be able to hand someone else Dido’s evidence, let them try a verdict, and show exactly where that evidence runs out. [Working outline](paper/there-and-back-again-outline.md)

## Give a first reader this record

Eve starts at 1. Each tick she multiplies by $3/2$ and halves the product if it reaches or exceeds 2. Alice places the numbers in increasing order around a hoop with 24 equally spaced notches, numbered 0 through 23. She puts 1 at notch 0 and $3/2$ at notch 14. Dido keeps that first piece of 14 spaces.

At a later halving Dido sees Alice at notch 4. At the next halving she sees notch 8 and hears H. This tells her there were two moves and one wrap. The middle arrival was silent.

**Did both moves pay 14 spaces?** Hand the chalk to the reader and ask them to defend their answer. If two placements of the middle label give different verdicts on the same record, ask them to draw both and name one observation that would distinguish them.

## Keep this side for the writer

Dido can certify a total of $24+8-4=28$ spaces. To construct both trials, use the return $9/8\to27/16\to81/64$. Put $9/8$ at notch 4 and $81/64$ at notch 8. Either middle notch below fits between the mark for $3/2$ and the seam at 2. Interpolating between the labels in native order gives a fixed increasing scale in each trial.

| Middle notch | First advance | Second advance | Both paid 14? |
| ---: | ---: | ---: | --- |
| 18 | 14 | 14 | Yes |
| 19 | 15 | 13 | No |

Both paths hit a peg at notch 18 on the first move. In the trial with a private controller, hold the marker at the silent arrival and place a fresh peg 14 spaces ahead. From 18 the new peg is at 8 and the closing contact counts. From 19 it is at 9 and the marker stops one space short. One “all reached” bit at closure distinguishes the paths. The notch arithmetic is a paper calculation using the checked contact rule. [Peg and closure rule](PASSAGE-AT-A-SILENT-MOVE.md#what-a-local-strike-certifies)

**Listen for the limit of the verdict.** Even the first row pays $14/24=7/12$ of a turn per move on this return. That cannot be $\log_2(3/2)$, since equality would give $3^{12}=2^{19}$. A reader ready to teach the result can say what would justify identifying the whole scale. For an irrational stride and one fixed rooted nondecreasing reading from $[1,2)$ to $[0,1]$, checks against the first piece recognize the logarithm exactly when the checked moves start densely. [Lean recognition criterion](formal/Arithmetic/DenseChecks.lean#L575)
