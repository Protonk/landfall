# What the reader can do at the board

A proposed reader brief for *There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle*.

## The reader’s three prerequisites

If you have been lost in a tree and found your way back, you know horizontal movement is expensive. Once you have followed one irrationality proof closely enough to remember the moment it snapped shut, you know what "never" means. When you feel two clocks disagree — music against a metronome, jet lag, any moment where time is out of phase — you know lineal correction is not as easy as it seems. [Adapted from the opening of *Landfall*](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L32)

**Where to begin.** A reader who brings those experiences can be made ready. Work through the fraction multiplications, comparisons of powers of two, and clockwise counts on the hoop as they arise. Introduce the logarithm when the reader has a reason to measure a turn. By the last page the reader should be able to do two things without prompts. Hand someone else Dido’s evidence, let them try a verdict, and show exactly where that evidence runs out. Then give the argument that takes a local rule to a whole scale. Use the two board tasks below and keep the writer’s side covered. [Working outline](there-and-back-again-outline.md)

At the end of §3, give a partner the opening and third-closing slips. Have them judge a fourth H and then a fourth G with the coordinates covered. On later sittings the four [ruler and bookmark sheets](figures/rulers-and-bookmarks/README.md) supply room for the rank count, the two chains, the comma board, and the finite tally. Each exercise can also be worked on blank paper from the manuscript.

## Give a first reader this record

Eve starts at 1. Each tick she multiplies by $3/2$ and halves the product if it reaches or exceeds 2. Alice places the numbers in increasing order around a hoop with 24 equally spaced notches, numbered 0 through 23. She puts 1 at notch 0 and $3/2$ at notch 14. Dido keeps that first piece of 14 spaces.

At a later halving Dido sees Alice at notch 4. At the next halving she sees notch 8 and hears H. This tells her there were two moves and one wrap. The middle arrival was silent.

**Did both moves pay 14 spaces?** Hand the chalk to the reader and ask them to defend their answer. If two placements of the middle label give different verdicts on the same record, ask them to draw both and name one observation that would distinguish them.

## Give the reader a blank hoop

Eve’s stride $\theta=\log_2 m$ is irrational. Alice fixes one nondecreasing scale $f:[1,2)\to[0,1]$ with $f(1)=0$. The checked moves start in every open interval. Each pays the piece $\rho=f(m)$ that Dido kept on the first move.

Someone points to a label Eve has never visited. “Alice could have put this one in the wrong place. Who would know?” Give the reader the chalk and let them answer from those rules. Ask for an argument they could give the next reader with the book closed.

## Let the next reader set the question

Once the partner has handed on the chalk, give them Fable’s three-move question. Ask for a verdict before offering the extra replay. At the handoff, leave the equality lamp visible and cover the G-only counter face. [§13.5. What must we keep for the next question?](THERE-AND-BACK-AGAIN.md#135-what-must-we-keep-for-the-next-question)

For a reader who receives an entire PDF at once, give them just the exercise page. In this directory with Poppler installed, run `pdfseparate -f 31 -l 31 THERE-AND-BACK-AGAIN.pdf chalk-%d.pdf` and share `chalk-31.pdf`. The writer’s calculations and the proof links are in the full edition.

## Keep this side for the writer

Dido can certify a total of $24+8-4=28$ spaces. To construct both trials, use the return $9/8\to27/16\to81/64$. Put $9/8$ at notch 4 and $81/64$ at notch 8. Either middle notch below fits between the mark for $3/2$ and the seam at 2. Interpolating between the labels in native order gives a fixed increasing scale in each trial.

| Middle notch | First advance | Second advance | Both paid 14? |
| ---: | ---: | ---: | --- |
| 18 | 14 | 14 | Yes |
| 19 | 15 | 13 | No |

Both paths hit a peg at notch 18 on the first move. In the trial with a private controller, hold the marker at the silent arrival and place a fresh peg 14 spaces ahead. From 18 the new peg is at 8 and the closing contact counts. From 19 it is at 9 and the marker stops one space short. One “all reached” bit at closure distinguishes the paths. The notch arithmetic is a paper calculation using the checked contact rule. [Peg and closure rule](../../PASSAGE-AT-A-SILENT-MOVE.md#what-a-local-strike-certifies)

**Listen for the limit of the verdict.** Dido can certify the two payments in the first row once she has the controller’s bit. The student at the board also knows the native label $3/2$ and can rule out $14/24=7/12$ as its logarithm by comparing $3^{12}$ with $2^{19}$. That power comparison belongs to the student. In the move game Dido must judge with the piece, the supplied marks, and the reported events.

**One way to settle the blank hoop.** First, lift the marks by their whole turns. Use order to follow $k$ checked hops from the root with starts just above, or just below, each needed departure. Density lets the reader keep the total gaps under one turn. A lifted endpoint differs from its true phase by at most one more. Thus $|k\rho-k\theta|\le2$ for every $k$, forcing $\rho=\theta$.

Next, suppose a visited mark reads too high by $\eta$. Choose a later phase less than $\eta$ below a whole turn. Carry the excess along the upper chain, choosing gaps small enough to finish below that turn. Its reading would exceed the rooted mark there. A low mark gives the reverse contradiction just above a whole turn. Finally, trap the stranger’s label between visited labels whose known logarithms approach its logarithm from both sides. Alice granted order, which is enough to squeeze her reading too. A reader who can make these three moves has taught why dense starts suffice. The construction for a missed interval is worked in §10.3. [Ordered-hop proof](../../DENSE-CHECKS.md#why-dense-starts-force-the-reading) · [Lean recognition criterion](../../formal/Arithmetic/Recognition/DenseStarts.lean#L339)

A reader can also begin the high-or-low contradiction at the stranger itself. Alice has promised a reading there, so order licenses the step to the first actual checked departure. Accept either argument. [The writer’s side](THERE-AND-BACK-AGAIN.md#the-writers-side-of-the-two-hoops-134)

**Check every whole-notch drawing for Fable's record.** On the rooted stretch in Appendix B, the native order puts the covered halving $h$ between 0 and 6 and the silent mark $k$ between 14 and 24. Lift the drawing, give the counter its two reversals, and submit your table to both kernels. With the pinned tools installed, these commands run from the checkout or the extracted packet.

```sh
work=$(mktemp -d)
python3 - <<'PY' > "$work/drawings.tsv"
for h in range(24):
    for k in range(24):
        a, b, c = (24 + h) - 12, k - h, 54 - (24 + k)
        fits = 0 < h < 6 and 14 < k < 24 and a - b + c == 14
        print(h, k, "yes" if fits else "no", sep="\t")
PY
sh clients/check.sh "$work/drawings.tsv"
```
