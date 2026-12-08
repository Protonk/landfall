# Can the same count do more work in *There and Back Again*?

Research on the paper at `daaa0f5`. Four Astra investigations tested the board, rounded laps, bookmark waits, and polygon cuts. A fifth Astra received the four results and argued for rebuilding the route around G–H–H. This note records the experiments and the resulting recommendation. The manuscript and its proof libraries are the inputs to the study. [Paper](../../THERE-AND-BACK-AGAIN.md) · [Observer and declaration map](../../../../AUDIT-HANDOFF.md)

## Give the reader a verdict in the first sitting

Try G–H–H just after the reader has acted as referee in §3. Keep Poincaré with the first tick count and Bowen with the tree. Hand the reader two slips, “opening” and “third closing.” Cover the root tick and native positions. G means one multiplication to the next halving and H means two. The opening could be anywhere from $4/3$ up to $3/2$. Have the reader carry that strip through a G and two Hs. Those Hs are forced. They move the second bookmark even though they leave the first strip just as wide. The two positions are now $x$ and $243x/256$.

Mark their separation on two scales. On the additive scale it is $13x/256$. On the octave scale it takes a factor of $256/243$ to get back. Which bookmark has the larger excess of octave reading over additive reading? Both answers occur on the rooted walk. Let somebody else take the slips and hear one more H. This time $x<1024/729$, so the additive span is less than $52/729$. Can fourteen such spans fill a turn? $14\cdot52=728$. Can fourteen copies of the ratio clear an octave? In $(1+13/243)^{14}$, just the terms of degrees one and two already sum to more than one, since $14\cdot13\cdot243+91\cdot13^2=59{,}605>243^2=59{,}049$. Thus
$$
13x/256<52/729<1/14<\log_2(256/243).
$$
The opening wins. A reader can do this with two strips, addition, multiplication and a covered coordinate. The $1/14$ cut already occurs in Lean. The attached Lean and Rocq clients apply it to real and rational openings respectively. The published receiver carries the different lower edge $19/256$ across an actual handoff. Its two-process replay still demonstrates something this short comparison does not test. [Lean certificate](../../../../formal/Arithmetic/BookmarkTrace.lean#L28) · [Rocq handoff](../../../../rocq/Trace.v#L25) · [Lean client](Short.lean) · [Rocq client](Short.v)

Try G as the fourth card on a second hand. Its strip $[1024/729,3/2)$ contains the tie and actual openings on both sides. The answer is *wait*. In fact the earliest a hand can certify that the third closing wins is report 31, **28 additional reports**. The first 30 cuts all lie below the tie. The 31st enters above it, cutting off a region where every opening gives the closing the win. The first rooted opening in that region is at tick 307. The reader can see why in the 24-column rectangle below. A ten-column game can demonstrate a win for the opening and genuine uncertainty. It cannot display both kinds of definite verdict.

**Give the same player a second job.** Did every multiplication pay Alice’s first piece? Even revealing all the post-halving marks leaves room for the bent ruler of §10.3. It agrees with the logarithm below $3/2$. On this very hand, after the G the first H has silent middle position $9x/8>3/2$ for an actual eligible opening. The bend reads low there. Both moves together pay the right total, with one short and one long. The extra H that settled the bookmark question gives Dido no private signal at that middle arrival. Now there is a reason for the peg and acknowledgement, and later for recognition from dense starts. [Three scales on one return](../../../../formal/Arithmetic/SilentPassage.lean) · [Dense-start criterion in Rocq](../../../../rocq/dense/Criterion.v)

## One rank of slack on every exact fifth

Take one complete primitive rounded lap, discard its transient and omit the repeated closing key. Let $S$ be its $p$ distinct positions and $c$ its wraps. Read $C_S(t)$ by counting positions strictly below $t$. Keep these in integer rank units. Under an **exact** fifth $T$, the points $Y=T(S)$ round down bijectively to $S$. For each stored landing $s$, draw the interval $(s,y]$ up to its exact landing. Each interval lies in its own grid cell. Thus at any cut $t$ the difference $C_S(t)-C_Y(t)$ is zero or one. The open left and closed right ends follow from the strict visit count.

Cut the source list at $4/3$. The $c$ wrapped exact landings come first in the destination list and order is preserved on each piece. For every native departure $x$,
$$
C_Y(Tx)=C_S(x)+c-p\,\mathrm{wrap}(x).
$$
Consequently a move of Eve’s exact walk costs **$c$ or $c+1$ ranks** on this ruler. On a rounded lap move it costs exactly $c$, since rounding keeps the exact landing’s rank among the landings. At $N=16$, move four costs four on the lap and five on the exact walk. At $N=14$ the rooted transient $21\to15$ pays just three on its eventual four-rank lap ruler. Exhausting the cut points and intervening open intervals gave 7,434 checks across all 130 primitive laps for $1\le N\le120$. [Integer transitions and existing Lean results](../../../../formal/Arithmetic/NativeCycle.lean) · [Finite checks](checks.py)

The distinction between an error in ranks and scaled rounding bias matters. For each rounded landing $k/N$, its exact-to-stored ratio is less than $(k+1)/k$. Over a lap the product is $2^{p\theta-c}$, where $\theta=\log_2(3/2)$. The product of the upper bounds over distinct landing keys is at most $\prod_{k=N}^{2N-1}(k+1)/k=2$. The actual product exceeds one since $\theta$ is irrational. Hence $c=\lfloor p\theta\rfloor$. The one-step bound in §6.5 also gives $0<\theta-c/p<\log_2(1+1/N)$. Along any sequence of finer grids this forces $p$ to grow beyond each fixed bound, since only finitely many fractions in $[0,1]$ have bounded denominator. Periods need not grow from one grid to the next. The result leaves the four low-bit proportions and the scaled-bias limit experimental.

### Use the same ordered moves three times

Draw the issued marks on a lift, with anchors $(j,j)$ at integers and heights within one of their true coordinates. The horizontal coordinate is in turns. Heights respect order. Each checked move advances by $\theta$ horizontally and by an amount in $[L,U]$ vertically. Assume that within distance $h$ on **each** side of every coordinate there is a checked start, including an exact match if available.

Start at an anchor. Move to a checked start on the right, follow its arrow, and repeat $k$ times. The final height is at least $j+kL$ and its coordinate is at most $j+k(\theta+h)$. Starting on the left gives height at most $j+kU$ and coordinate at least $j+k(\theta-h)$. The one-turn height allowance gives $L\le\theta+h+1/k$ and $\theta-h-1/k\le U$. These are finite tests for any proposed separation. Taking arbitrarily long chains removes $1/k$.

Now lay down the first $K$ true orbit landmarks, counting the root. Let $G_K$ be their largest circular gap and $A=(K-1)h$. To bound an assigned height $H_t$ at $t$ from above, find a lifted landmark $z=j+n\theta$ in $[t+A,t+A+G_K]$. Even the chain of $n$ leftward choices from $j$ finishes at or above $t$ horizontally, and its height is at most $j+nU$. Use rightward choices at a landmark in $[t-A-G_K,t-A]$ for the lower bound. Substitution gives
$$
|H_t-t|\le G_K+(K-1)(2h+U-L).
$$
For a test that stops after $k$ arrows to estimate the rate, add $(K-1)/k$ to the bound. Every comparison in this construction is between supplied marks or their integer translates. It works for marks issued only at arrivals. A stranger’s label requires the separate commitment that Alice has assigned a reading there.

| Use | What the reader supplies | What the count buys |
| --- | --- | --- |
| Rounded ruler, §6.5 | The rank identity holds at every exact start. Set $h=0$, $L=c/p$, $U=(c+1)/p$. | Uniform error at most $G_K+(K-1)/p$. Choose a finite mesh first, then a grid with a long enough lap. This replaces averaging rounded blocks around a lap. |
| Exact recognition, §§9.3–10.2 | At dense checked starts $L=U=\rho$. Use any positive $h$. | The two chains force the rate. Choose $K$ for a small orbit gap and then $h$ for that $K$. This forces each issued mark. The missed-interval rival still has to be built for the converse. |
| Finite recognition, §11.4 | A verifier covers the circle to radius $\delta$. The public total and each move’s lower bound give $h=2\delta$, $L=\rho-\varepsilon$, $U=\rho+2\varepsilon$. | The very same estimate gives $G_K+(K-1)(4\delta+3\varepsilon)$. The caller still has to obtain grants for the silent moves, and the verifier has to locate the starts. |

**What both kernels checked in this experiment.** Given ordered, possibly partial marks, checked moves in $[L,U]$ and starts within $h$ on both sides, both provers constructed the two length-$n$ chains. Give them an assigned target, two anchors, the two bracketing landmarks with offsets at most $B$, and a number $e\ge0$ with $[\!L,U\!]\subseteq[\theta-e,\theta+e]$. Both conclude $|H_t-t|\le G+B(h+e)$. In the paper calculation above, take $B=K-1$, $G=G_K$ and $e=h+U-L$. Choosing the landmarks from the orbit gaps, deriving this value of $e$, and supplying the hypotheses from each of the three games are paper steps. The rank identity and the rounded-ruler corollary also remain paper derivations. [Lean experiment](OrderedArrows.lean) · [Rocq experiment](OrderedArrows.v)

The existing Lean library proves forcing for issued marks by ordered chains. The existing Rocq library proves forcing for a committed full scale by taking right limits and recovering the assigned values. This experiment gives both a finite argument on the weaker, issued-mark domain. Substituting it in those libraries would require connecting their own move records, coordinates and coverage hypotheses. [Lean ordered hops](../../../../formal/Arithmetic/Recognition/OrderedHops.lean) · [Rocq forcing](../../../../rocq/dense/Forcing.v) · [Comparison of the two domains](../../../../rocq/dense/README.md)

## Let the reports set the clock

For the fixed G–H–H pair, take the tie $x_*=(256/13)\log_2(256/243)$. Make a reference strip by running the G/H rule from that point. With a common prefix, both openings have been multiplied by the same positive rational $a$. The next tag compares the initial label with $4/(3a)$. The tie’s side of that rational cut can be computed by an integer power comparison. It never falls on the cut. Hearing H when the reference says G puts the actual opening to the left of the tie, where the opening wins. Hearing G when the reference says H gives the third closing. Until the first disagreement, the word still admits actual rooted openings on both sides, by density. For each actual opening, a future cut falls strictly between it and the tie, since the inverse report rotation is dense. This one strip gives the earliest decision, pointwise finitude, and arbitrarily long finite waits. Counting how **often** its prefixes survive is additional work.

For an arbitrary bookmark pair keep the opening interval $[\ell,h')$, the role names and the frozen $b$. Compare its two scaled edges $|1-b|\ell, |1-b|h'$ to $\log_2\max(b,1/b)$ using the existing rational power predicate. Under the fixed public word and selection rule, both signs are possible exactly when the tie is inside the interval. The next tag updates the same interval. Some pairs already have a winner at selection. After a single G, the hypothetical tie is $4\log_2(4/3)>3/2$, outside the opening band. The endpoint comparison handles it directly. Replacing many bisections by two power comparisons optimizes reports; the integers involved can be much larger. [Lean power predicate](../../../../formal/Arithmetic/Bookmarks/Enclosures.lean) · [Rocq power predicate](../../../../rocq/LogBounds.v)

| Actual opening at root tick (verifier only) | 6 | 11 | 18 | 23 | 30 | 35 | 42 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Additional reports needed for a unique winner | 4 | 1 | 4 | 1 | 4 | 1 | 183 |
| Additional reports used by the scheduled receiver | 7 | 1 | 7 | 1 | 7 | 1 | 183 |

Counting the second row of waits by the first ten columns gives 34 strokes. The first row gives the paper’s 25. There is a second trap here. Through six tags, trials 11 and 42 give GHHHGH and GHHGHH. Even the counts of each letter, the frozen ratio, the current product and the last tag agree. The ordered words carry different information and the actual winners differ. [Rocq opposite histories](../../../../rocq/Trace.v) · [Lean opposite histories](../../../../formal/Arithmetic/BookmarkTrace.lean) · [Exact replay and cuts](checks.py)

### The comma makes a rectangle on the tally sheet

Write the fifths rate as $\theta$ and the report rate as $\alpha=2-1/\theta$. A pair of integers $(p,q)$ with $q\theta$ near $p$ gives a report approximation $(2p-q)/p$, since
$$
p\alpha-(2p-q)=(q\theta-p)/\theta.
$$
The fifths fractions $7/12,24/41,31/53$ become $2/7,7/24,9/31$. The report error $e=7\alpha-2$ is the twelve-fifths comma in units of the opening strip. Draw the inverse cuts through depth seven. The tie sits in $[1-e,1)$. It stays in that very interval through depth 30. Thus columns 5 through 28 have the same shaded width and the same population of rows. The limiting contribution of those 24 columns is $24e/|J|=24e/\alpha$, about 2.761 strokes per eligible row.

Here is a paper check of the plateau. The vectors $(7,2)$ and $(24,7)$ have determinant one and errors $e>0$ and $24\alpha-7<0$. A cut that enters the strip must have $0<j\alpha-i<e$. Express $(j,i)$ in this integer basis. Opposite signs of the coefficients would make its error at least $e$, make it nonpositive, or give $j<0$. Hence both coefficients must be positive and $j\ge31$. At 31 the cut really enters. In native coordinates the cuts at 7 and 31 are $2^{18}/3^{11}$ and $2^{83}/3^{52}$. The first is below $37/25<x_*$ by the existing tie certificate. The second is above rooted arrival 42, which is above the tie, since $3^{94}<2^{149}$. Both cuts are below the seam $3/2$. Counting the reflected inverse cuts gives their positions without logs. The sibling’s fixed-step polygon construction suggested this test. Its cosine time series $T_j(\cos t)=\cos(jt)$ gives the same samples for $t$ and $-t$. The directed cut matters here. [Paper’s tie certificate](../../THERE-AND-BACK-AGAIN.md#tally-key) · [Frozen three-gap worked example](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/rotations/3DT-BRIEF.md) · [Frozen Chebyshev register](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/OLD-TIME-RELIGION.md#L356-L361)

**Prove that the total can beat any proposed average with finite counts.** Keep the paper’s rational-polygon comparison for exact rotations. For each large convergent denominator $q$, select depths $\lceil q/4\rceil$ through $\lfloor q/2\rfloor$. They give at least $q/8$ columns with tie gaps of length at least $1/(2q)$ by the relative displacement of two polygon marks. Take $g$ disjoint groups, then a further convergent denominator $Q\ge12\max q$. In **every** consecutive block of $Q$ halving openings, a column in the group for $q$ receives at least $Q/(2q)-3\ge Q/(4q)$ strokes. Each group therefore gives at least $Q/32$ strokes. There are at most $Q$ eligible rows per block. Through $M$ openings the ratio is at least $gQ\lfloor M/Q\rfloor/(32M)$ once there are rows. Choose $g/32$ above the proposed average, then take enough full blocks to absorb the last partial block. This proves the finite-width assertion directly. For the individual column frequencies keep the original division by the number of eligible rows. An actual block of 9,126 halvings supplied 2,651 eligible rows and 3,308 and 10,294 strokes from the groups for 24 and 179 alone. [Existing finite-width proof](../../THERE-AND-BACK-AGAIN.md#bookmark-tally) · [Block count](checks.py)

## What the 46-space board rules out

Equality on the board forces payments $25/46$ and $27/46$ of a turn. Could an optimal board be the visit ruler of a single rounded lap? The first fraction requires $46\mid p$. The entire spread of exact payments on that ruler is at most $1/p\le1/46$. The board requires a spread of $2/46$. This uses both exact results and explains why the two drawings cannot be substituted for each other.

There is also an information test. Start with the writer’s optimal board. At each of the six successive multiplication positions beginning at tick 30, pin readings $24,4,32,13,40,21$. Pin those same six readings at the corresponding positions beginning at tick 42. Sorting all the labels together preserves order, every original sixteenth and every original fifth. Joining neighbors therefore still attains the two-space price at every subdivision depth. Yet the native spans satisfy $d_{30}<3/40<\log_2(256/243)<7/93<d_{42}$. Even showing all six board marks leaves the two winners different. The board pays for its own sharp extremum. It buys a counterexample to a proposed decoder, while the twelve-fifths *comma* buys the bookmark rectangle. [Original board certificate](../../ruler_checks.py) · [Extended order check](checks.py)

## Which work would disappear?

The strongest conservative option would give §6.5 the rank experiment immediately and let the reader use the same ordered arrows again in §§10–11. Two independent proof obligations then become applications. The reader can retire the rounded-block averaging argument and the second derivation of the finite forcing estimate. The exact polygon count still earns its place in the wait tally. On the bookmark side, the single cut strip can supply the fixed-pair ambiguity, eventual decision and lack of a deadline before its columns are counted. Counting rows versus columns and making the disjoint groups are still necessary for the theorem about averages. The new cost is a disjoint-interval count on one lap and a statement of the ordered-arrow bound general enough to include issued marks.

The counter-reader argued for playing the bookmark trial immediately after the five-move table in §2.1. I would test it after §3’s first-piece experiment. This lets the same student give two verdicts on the same play while remembering which test Dido started with. On a later sitting, ask which openings should vote. Poincaré’s clock, Bowen’s tree and tilings, and the rational polygon now do work that the first verdict did not require. The Euclidean rectangle still has to be cut when the paper claims what the next denominator or the covered remainder allows. Day’s eventual refinement needs the shape and scale of the defect; one pair of bookmarks supplies only a comparison. The finite-message lower bound in §8 also has its own late query. These are genuine costs of replacing the original route wholesale.

**Decision for a reader trial.** Cover the coordinates and give two hands, G–H–H followed by H or by G. Can the reader defend *opening* on one and *wait* on the other, then draw two possible silent middle marks on a return with the same endpoint total? Have the reader say what extra observation could distinguish those drawings. Success would warrant making the bookmarks a recurring lead. A request for both definite winners in a short trial runs into the 28-report lower bound. The investigation establishes reductions in proof obligations. A page saving or a teaching advantage needs the two routes tried with readers.

## Reproduce the experiments

From the repository root, the first command repeats the exhaustive small-grid checks, the augmented board, the exact wait and scheduled wait, the 24-column plateau and the two finite block tallies. Logarithms in the wait comparison are enclosed by rational sums with a geometric tail bound. Both sides of each dyadic decision must fall in the same cell. The second and third commands reproduce the original board and width-ten sheet.

```sh
python3 -B papers/there-and-back-again/experiments/paper-compression/checks.py
python3 papers/there-and-back-again/ruler_checks.py board
python3 papers/there-and-back-again/ruler_checks.py tally
```

With the repository’s pinned Lean and Rocq environments, run the following from the repository root. The two `OrderedArrows` files check the stated finite chain and landmark estimates. The two `Short` clients check the fourth-H verdict. The general earliest-decision argument, the exact-step rank bound and the wait averages are paper results. Lean checks eventual decision for its existing all-pair receiver. Rocq checks finite-prefix soundness and the concrete handoff. [Existing cross-prover scope](../../../../rocq/README.md)

```sh
(
  cd formal || exit 1
  lake build Arithmetic.BookmarkTrace &&
    lake env lean ../papers/there-and-back-again/experiments/paper-compression/OrderedArrows.lean &&
    lake env lean ../papers/there-and-back-again/experiments/paper-compression/Short.lean
)
work=$(mktemp -d)
cp rocq/Receiver.v rocq/Rooted.v rocq/LogBounds.v rocq/Soundness.v papers/there-and-back-again/experiments/paper-compression/*.v "$work/"
(
  cd "$work" || exit 1
  for unit in Receiver Rooted LogBounds Soundness Short OrderedArrows; do
    rocq c -q -Q . Bookmark "$unit.v" || exit 1
  done
  rocq check -silent -Q . Bookmark Bookmark.Short Bookmark.OrderedArrows
)
```
