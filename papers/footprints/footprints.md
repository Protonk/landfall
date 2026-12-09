# A Ruler Made of Footprints

**Abstract.** Eve multiplies by three halves, halves the product if it reaches or passes two, and rounds down to the grid. Given the departures from one complete lap and a starting slip, Dido can recover the order of travel by sorting the slips and counting how many departures wrap. To read a mark $x$, she takes the fraction of slips strictly below it. As the grid grows finer, these readings converge uniformly to $\log_2 x$ on $[1,2]$, whichever complete lap she chooses on each grid.

> “It's called wayfinding, Princess. It's not just sails and knots. It's seeing where you're going in your mind. Knowing where you are by knowing where you've been.”\
> — Disney’s Maui

Eve left one slip at each departure. Dido picked them up after one complete lap and sorted them. Here they are. Each number is in sixteenths.

$$
\boxed{16}\quad\boxed{18}\quad\boxed{20}\quad\boxed{22}\quad
\boxed{24}\quad\boxed{27}\quad\boxed{30}
$$

Eve's rule was to multiply by $3/2$, halve if the product reached or passed 2, then round down to the nearest sixteenth. The stored landing became her next departure. Put your finger on 16. Can you visit the slips in Eve's order without multiplying each one by $3/2$?

A complete lap gives you every departure once, up to the first return to the starting slip. If you record a walk yourself, discard any lead-in before the cycle and cover the repeated key at the end.

Make one cut in the row. A departure wraps when it is at least $4/3$, and $20/16<4/3<22/16$. The three slips on the left go forward without wrapping. The four on the right wrap. Where will the four go in the sorted row of landings?

Their exact landings lie below $3/2$. The other three land at or above $3/2$. Each block keeps its order, since multiplication by a positive number preserves order and rounding down preserves weak order. Rounding can send two keys of the full grid to the same place. Here every slip has a predecessor on the lap. Seven departures must account for seven different landings, so there is no tie. The four wrapped landings fill the first four places. The landing from 16, first in the other block, fills the fifth.

Match the two ordered blocks to their landing places. Every slip advances four places in the row, circling back when it runs out of slips. Starting at 16 gives

$$
16\longrightarrow24\longrightarrow18\longrightarrow27
\longrightarrow20\longrightarrow30\longrightarrow22\longrightarrow16.
$$

Lift 18 off the table and close the gap. You still count four wraps. The shortened row points from 16 to 27, although Eve's first landing was 24. Put 18 back. Now lift out 22 and push its neighbors together. The row reads 16, 18, 20, 24, 27, 30. Circle its three wrapped departures. From 16 count three places to 24. Where do three more places take you? Compare with Eve's second landing. Restore all seven slips. If nobody told you where Eve began, you could start at any of the seven slips and tell the same journey around the circle.

<!-- page break -->

### Dramatis personae

**Eve**, the walker. She steps from the stored landing on the rounded lap. On the exact walk she keeps even a landing between notches and applies the same halving rule.

**Dido**, the collector of departure slips. With the complete row and a named start she can retrace the journey. She reads a label by counting the slips strictly below it and dividing by the number of slips.

**Alice**, the reader of the native grid. At a native notch she counts the notches strictly below it. On the sixteenths grid she divides that count by sixteen.

## Keep the slips. Let Eve walk exactly.

Dido can use the sorted row to give *any* label $x$ in $[1,2)$ a reading. Count the slips strictly below $x$ and divide by seven. Try $5/4$. Alice finds four of the sixteen native notches below it and writes $1/4$, the affine reading. Dido finds only 16 and 18 below 20 on the lap, so the same notch reads $2/7$. The floating-point word in *Landfall* gives the affine ruler by counting equal native notches. What ruler does arithmetic supply if each departure gets one vote? [*Landfall*, §0.][landfall]

Keep Dido’s slips for both walks. Subtract the departure reading from the landing reading and add one turn for a wrap. Start both walks at 16. On the rounded walk, store the landing rounded down to a sixteenth. On the exact walk, keep the landing itself. For three moves the landings are exact sixteenths. On move four both walks leave $27/16$, with five slips below it, and both wrap. One lands at $20/16$, the other at $81/64$. Put your finger on the slip tied with the stored landing. Count only the slips to its left. Now slide your finger to the exact landing. Which slip did you just pass?

It is $20/16=80/64$. It does not count below itself. It counts below $81/64$. The two payments are $(7+2-5)/7=4/7$ and $(7+3-5)/7=5/7$. [Move four in Rocq.][rocq-fourth]

**Every stored move on a lap.** Take a grid of mesh $1/N$ for any positive integer $N$. Let $S$ consist of the $p$ distinct departures on a complete lap, expressed as positions $k/N$. Write $C_S(t)$ for the number strictly below $t$, and let $c$ count the departures at or above $4/3$. The same two-block argument puts the last $c$ departures first in landing order. The rounding of the entire list preserves this order, since each stored landing occurs once. With $b(x)=1$ at or above $4/3$ and $0$ below it, the stored successor $z$ of $x\in S$ therefore satisfies

$$
C_S(z)+p\,b(x)=C_S(x)+c.
$$

Each stored step pays $c/p$ turns on this lap, including the turn credit at the seam. Take the rank on the right modulo $p$ and look up the unique slip at that rank. To check an exact step from the same key, read its exact landing against the slips. [Lifted rank rotation in Lean.][rank]

There are two ways to collect the slips. Dido took departures $k_0,\ldots,k_{p-1}$. The library counts arrivals $k_1,\ldots,k_p$. Closing the walk replaces $k_0$ with $k_p=k_0$. Going around once lets Dido count each key once. Stop after $16\to24$ and the departure below 20 counts once while the arrival counts zero. Go around twice and the arrival counter at 20 reads four, though only two distinct slips lie below it. [Arrival and departure counts in Lean.][visits]

<!-- page break -->

## What can an exact move pick up?

Keep $S$ for the ruler and give Eve the exact map $T(x)=(3/2)x/2^{b(x)}$. She may now depart from anywhere in $[1,2)$. Make a second row $Y$ from the exact landings of the lap keys. Pair each $y\in Y$ with the key $z=\lfloor Ny\rfloor/N$ where it would have been stored. The stored row is $S$ again.

Pass a cut $t$ across a pair. Its lower mark $z$ counts and its upper mark $y$ does not precisely when $z<t\le y$. If $z=y$ the interval is empty. Otherwise $(z,y]$ stays strictly below the next grid key. The lower marks are all different, so at any cut at most one pair contributes. In ranks,

$$
0\le C_S(t)-C_Y(t)\le 1.
$$

Now put the cut at $Tx$, even if $x$ is between slips. When $x$ does not wrap, all $c$ wrapped landings lie below $Tx$, followed by the landings from departures below $x$. When $x$ wraps, only wrapped departures below $x$ contribute. There are $C_S(x)-(p-c)$ of them. Both counts give

$$
C_Y(Tx)+p\,b(x)=C_S(x)+c.
$$

Read the landing on Dido's ruler by replacing $C_Y(Tx)$ with $C_S(Tx)$. **Every exact move pays $c$ or $c+1$ ranks**, including a move starting off the lap. On move four the cut at $81/64$ catches the pair whose lower mark is $80/64$.

**How large is one payment in turns?** Here the logarithm enters the proof. Write $x_i=k_i/N$ for the stored positions in travel order, $x_p=x_0$, and $y_i=Tx_i$. On going round, the stored factors cancel in the product

$$
\prod_{i=0}^{p-1}\frac{y_i}{x_{i+1}}
=\prod_{i=0}^{p-1}\frac{(3/2)x_i}{2^{b(x_i)}x_{i+1}}
=\frac{(3/2)^p}{2^c}.
$$

For a landing stored at $k/N$ the factor lies in $[1,(k+1)/k)$. Each landing key occurs once. Even using all the grid bounds gives only

$$
\prod_{k=N}^{2N-1}\frac{k+1}{k}=\frac{N+1}{N}\cdots\frac{2N}{2N-1}=2.
$$

The actual product is strictly smaller. Let $\theta=\log_2(3/2)$. It is irrational, since $\theta=a/b$ with positive integers $a,b$ would give $3^b=2^{a+b}$. Thus $2^{p\theta-c}$ lies strictly between 1 and 2. We have $c=\lfloor p\theta\rfloor$. Both $c/p$ and $(c+1)/p$ are within $1/p$ of $\theta$.

Each factor is also less than $1+1/N$, so the product is less than $(1+1/N)^p$. The shared Lean library proves this grid-dependent bound for every positive closed walk, even one run twice. The bound by 2 uses each landing key once. [Rounded walk and product bound.][product]

<!-- page break -->

## Put a mark where Eve has never stood

How many slips will Dido bring home? Take the logarithm of the grid-dependent product bound and divide by $p$. This gives

$$
0<\theta-\frac cp<\log_2(1+1/N).
$$

Fix a bound $P$. The fractions in $[0,1]$ with denominator at most $P$ form a finite set at positive distance from $\theta$. Once the upper bound falls below that distance, every lap has $p>P$. A single refinement can still shorten the journey. Try the rounded rule from 1. At $N=64$ the first repeated key is 72, at ticks 2 and 21. At $N=128$ it is 128, at ticks 0 and 12. The two periods are 19 and 12.

Set $F_S(x)=C_S(x)/p$ and include the endpoint readings $F_S(1)=0$ and $F_S(2)=1$. Give Eve the exact walk from 1. Each step adds $\theta$ to $\log_2 x$ and subtracts its wrap. Dido's payment differs from $\theta$ by less than $1/p$, with the same wrap. After $j$ moves her reading therefore differs from the true phase by at most $j/p$. Keep the first $K$ landmarks, counting the start. The largest error there is at most $(K-1)/p$.

We can make the largest gap between landmark phases as small as we like *before* choosing the grid. Divide a turn into $M$ equal intervals. Two of the first $M+1$ phases, the fractional parts of $j\theta$, share an interval. For their positive index difference $h$, the step $h\theta$ is an integer plus or minus some $0<d<1/M$. Look at the phases at indices $0,h,2h,\ldots,\lfloor1/d\rfloor h$. In either direction they go around in spacings of $d$, with a final gap of at most $d$. All belong to a finite initial stretch of $K$ landmarks.

Sort those $K$ landmarks and add the upper seam, whose reading is exactly 1. Hand Dido any real label $x$ in $[1,2)$. Take the consecutive landmarks $a,b$ with $a\le x<b$, using $b=2$ in the last interval. A label tied with a landmark is its own left endpoint. At each landmark the reading error is at most $E=(K-1)/p$. Monotonicity gives

$$
\log_2 a-E\le F_S(a)\le F_S(x)\le F_S(b)\le\log_2 b+E.
$$

The phase gap $\log_2 b-\log_2 a$ is at most $d$, so $|F_S(x)-\log_2 x|\le d+E$. Given $\varepsilon>0$, choose the landmarks for $d<\varepsilon/2$, then choose $N_0$ so every lap on every grid $N\ge N_0$ has $E<\varepsilon/2$. Now a challenger may inspect the grid and the completed lap before choosing $x$, even between its keys. Every choice still satisfies the same bound. If the challenger changes the label with the grid, the error tends to zero against the logarithm of that grid’s chosen label. Dido makes her ruler by comparing and counting. The proof identifies its uniform limit.

Take back the original seven slips. Where would you put $\sqrt2$? Dido squares the neighboring numerators and finds $22^2<2\cdot16^2<24^2$. Four slips lie below the mark, so she writes $4/7$. Every key of every finite grid is rational. Eve will never stand at $\sqrt2$ on any of these laps. Yet whichever laps Dido brings home on finer grids, their readings there approach $1/2$.

[landfall]: https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L34-L49
[rocq-fourth]: https://github.com/Protonk/landfall/blob/bf137dfdfa893a2bb093775e1d89e4f452e9c163/clients/footprints/SevenSlips.v#L42-L48
[rank]: https://github.com/Protonk/landfall/blob/78e0d95719809632b9642088a63710c385e1717f/formal/Arithmetic/NativeRank.lean#L27-L39
[visits]: https://github.com/Protonk/landfall/blob/78e0d95719809632b9642088a63710c385e1717f/formal/Arithmetic/NativeRank.lean#L71-L79
[product]: https://github.com/Protonk/landfall/blob/589d0cb1f9a63b54326c377f399b4ef9d692f7e4/formal/Arithmetic/NativeCycle.lean#L140
