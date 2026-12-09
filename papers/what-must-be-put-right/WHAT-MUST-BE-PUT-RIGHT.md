# What Must Be Put Right

**Abstract.** Alice stops her Euclidean divisions and hands Dido their reading on Minkowski’s question-mark ruler. If the positive division counts have known sum $S\ge 2$, exactly two histories give each possible stopped reading $v$. Appending a tail with reading $0\le t\le 1$ gives the two continuations $v-2^{-S}t$ and $v+2^{-S}t$. Dido can enter the magnitude of the change exactly. Asked to give the continued value, she can write $v$ and guarantee an error of at most $2^{-S}t$. No other entry gives a smaller worst-case error.

> How have you made division of yourself?\
> An apple cleft in two is not more twin\
> Than these two creatures. Which is Sebastian?\
> — Antonio in William Shakespeare’s [*Twelfth Night*, act 5, scene 1](https://www.folger.edu/explore/shakespeares-works/twelfth-night/read/5/1/)

Alice removes two squares from a rectangle. In one history she takes both in a single Euclidean division and records $(2)$. In the other she takes one in each of two divisions and records $(1,1)$. Asked to stop there, she writes $1/2$ in either case. Check her entries.

On Minkowski's question-mark ruler a count of $a$ squares acts on the reading $t$ of the unread tail by

$$
H_a(t)=\frac{2-t}{2^a}.
$$

To stop, put zero in place of the tail. For $(2)$ this gives $H_2(0)=2/4$. For $(1,1)$ work from the right. The inner $H_1$ sends zero to $1$, and the outer $H_1$ sends $1$ to $1/2$. Both entries are correct.

Fix a public integer $S\ge 2$. A history $h=(a_1,\ldots,a_m)$ records positive division counts with sum $S$. A final $1$ is legal. The acts determine the list even when two lists name the same fraction. Write $H_h=H_{a_1}\circ\cdots\circ H_{a_m}$. The slip gives the stopped value $v=H_h(0)$. At known $S$ it can equally give the integer $K_0=2^{S+1}v$. Alice's two slips both read $4$ in eighths.

**Every attainable stopped value has exactly two histories.** When has someone actually made a mistake, and when can the person holding the slip choose one repair that is right for every history still possible?

To find the partner of a history ending in $a\ge 2$, split its last count into $a-1,1$. The new ending gives $H_{a-1}(H_1(0))=2^{1-a}=H_a(0)$, and the common prefix acts on that same number. If the history ends in $1$, merge it with the preceding count. That count exists since $S\ge 2$.

Why only these two? Lay out $S$ squares in a row. A divider in any of the $S-1$ gaps starts a new count. Suppose the row after the first square has stopped value $w$. Leaving the first gap uncut increases its first digit by one, which halves the reading. Cutting the gap puts $H_1$ in front. The two readings are therefore

$$
v=w/2 \qquad\text{or}\qquad v=1-w/2 .
$$

At sum two both are $1/2$. From there the formulas keep every stopped value strictly between zero and one. At sum greater than two, $v<1/2$ thus forces an uncut gap and $w=2v$, while $v>1/2$ forces a cut and $w=2(1-v)$. Undo gaps until two squares remain. Only their gap is free.

Try $7/8$ at sum four. It goes back to $1/4$, then $1/2$. The first two gaps are cut, uncut. The two lists are $(1,3)$ and $(1,2,1)$. In general the $2^{S-1}$ histories give $2^{S-2}$ stopped values, with exactly this last choice at each one. Starting at $1/2$, the two formulas double the denominator and keep the numerator odd. The count therefore fills every odd multiple of $2^{1-S}$ in $(0,1)$.

### Dramatis personae

**Alice** performs the divisions and hands over the stopped value. She knows where she put the dividers.

**Dido** keeps the ledger. She gets the slip, a notice and an order naming the box she may correct.

**Eve** is offstage. A clerk appends the announced digit to Alice's actual history and tells Dido when the old entry was reused.

## Two boxes in Dido's ledger

Dido keeps the ledger after Alice hands over the slip. A clerk appends the digit $2$ to whichever history Alice performed. Dido's new line calls for the continued value and the magnitude of its change from the stop. She copies $1/2$ into the value box and enters zero in the change box. The clerk gives her a truthful notice, *The old entry was reused.*

Use question-mark units in both boxes. Pencil in $v=1/2$ for Alice’s stopped entry. Beside it put $t=H_2(0)=1/2$ for the tail supplied by the clerk’s new digit. Substitute $t$ in both heads before choosing what to cross out. The actions are $H_2(t)=1/2-t/4$ and $H_1(H_1(t))=1/2+t/4$.

| Alice's history | Old value | Continued value | Signed change | Magnitude |
|:---|---:|---:|---:|---:|
| $(2)$ | $1/2$ | $3/8$ | $-1/8$ | $1/8$ |
| $(1,1)$ | $1/2$ | $5/8$ | $+1/8$ | $1/8$ |

Fold the history column out of sight while choosing a ledger entry. Unfold it to check the entry on each possible run. Dido has the public sum and appended digit, the stopped slip, her new line $(1/2,0)$ and the notice. An entry is a mistake when it fails the instruction in force on the history that actually occurred. Alice's stopped entry met its instruction. Both of Dido's entries on the new line fail on either history.

Run two trials with the same history, copying, notice and ledger. In each trial Dido receives one order fixed before she can write. She may put a number in the named box.

**Correct the value.** Writing $3/8$ succeeds in the first row and $5/8$ in the second. No number she writes can equal both.

**Correct the magnitude of the change.** Cross out zero and write $1/8$. This repairs the second box in either row. The $1/2$ in the new value box is still wrong.

Suppose instead the slip showed a guess of $3/8$ for the continued value. A reader who watched $(1,1)$ would see a mistake. Given just the guess, Dido must also allow $(2)$, on which it is correct. A trustworthy notice that *this guess is wrong* would exclude $(2)$. The actual notice about reusing $1/2$ is true on both histories.

**The common repair criterion.** Fix the order $q$ and an attainable record $r$. Let $C(r)$ be the set of histories consistent with what the actor received, including any notice. Let $A(r,q)$ be the actions the actor can carry out now. For each history $h$, let $G_q(h)$ be the actions that would discharge this order there. The actor can choose a repair from the record exactly when

$$
A(r,q)\ \cap\ \bigcap_{h\in C(r)}G_q(h)\ \ne\ \varnothing .
$$

Indeed, a rule reading $r$ under $q$ takes one action there. To guarantee success it must belong to each set displayed. Conversely, choose a member of the intersection and perform it on receipt of $r$ under $q$. The two value entries show why finding an action *after* selecting each history gives a weaker conclusion. For the magnitude order, $1/8$ witnesses the intersection.

## What can Dido write without the sign?

Return to any public $S\ge 2$ and attainable $v$. Announce a tail $0\le t\le 1$ to Dido. The slope of each $H_a$ is $-2^{-a}$, so composition gives $H_h(t)=v+(-1)^m2^{-S}t$. Splitting the final digit adds one division. Thus for **every** such slip the two possible readings are

$$
v-d,\quad v+d,\qquad d=2^{-S}t .
$$

If the order specifies a single number $F(y)$ from the continued value $y$, Dido can write it exactly when $F(v-d)=F(v+d)$, assuming she can evaluate and write the common number. To work for every announced tail, $F$ must agree at points reflected about $v$ throughout $[v-2^{-S},v+2^{-S}]$. To work on all slips it must pass this test at each attainable stop. Distance from $v$ and squared distance give $d$ and $d^2$. The value itself and the signed change each require the choice of side whenever $t>0$. At $t=0$, carrying forward $v$ and writing zero change would be correct.

Alice could toggle a bit at each division and leave an instruction to subtract $d$ for odd or add $d$ for even. She must still have the parity when she makes that instruction. A clerk with the actual list could replay it on $t$. Told simply to replay from the stopped slip, Dido can reconstruct and run *both* lists. In the shared handoff Dido receives the stopped integer and a fixed-width message. Only then does she learn whether to stop or append $2$, and which bit of the result to give. Histories with the same record must agree on every such answer. One additional bit suffices, and some pair forces that cost at each $S\ge2$. The last-gap argument locates the ambiguity at every value.

Now give the order *write any real number within $\varepsilon$ of the continued value*, with $\varepsilon\ge 0$ and equality allowed. The two closed intervals of acceptable entries have centres $v-d$ and $v+d$ and radius $\varepsilon$. A common entry $x$ must satisfy both inner bounds,

$$
v+d-\varepsilon\ \le x \le\ v-d+\varepsilon .
$$

These bounds suffice, and they leave room exactly when $\varepsilon\ge d$. At equality $v$ alone works. Below $d$ Dido must learn which side occurred. On the opening slip, at tolerance $1/8$, she may erase and re-enter $1/2$.

Try a tolerance of $3/16$. The first row permits $[3/16,9/16]$ and the second permits $[7/16,13/16]$. From their overlap Dido chooses $7/16$ to replace the stale entry. It misses $3/8$ by $1/16$ and $5/8$ by $3/16$. Here the two rows accept different sets of answers. One entry satisfies both.

<!-- page break -->

## Cut a strip at one third

In Figure 1 of Kesseböhmer and Stratmann, a point on the ordinary unit ruler is black if some partial sum of its continued-fraction digits equals $S$. Adding the black lengths gives the Lebesgue measure of that set. The number of histories doubles with each new square. The authors prove that the black length tends to zero.

Take the left black component at $S=3$. It hides a join at $1/3$. On this native ruler one digit acts by $B_a(u)=1/(a+u)$, where $0\le u\le1$ is the unread native tail. Lay out both possible continuations before changing rulers.

$$
B_3(u)=\frac1{3+u},\qquad
B_2(B_1(u))=\frac{1+u}{3+2u}.
$$

At $u=0$ both give $1/3$. At $u=1$ they give $1/4$ and $2/5$, so the lengths are $1/12$ and $1/15$. We draw closed strips since individual endpoints have zero length. The other two heads, $(1,1,1)$ and $(1,2)$, meet at $2/3$ between $3/5$ and $3/4$. Four histories give total native length $2(1/12+1/15)=3/10$.

![Stops aligned, with the same unit of length in both rows. Each far end is reached at tail one.](continuation-strips.svg)

On the question-mark ruler $Q$ the tail reads $t=Q(u)$ and $Q(B_a(u))=H_a(t)$ on $[0,1]$. Zero and one keep their labels. The stop reads $1/4$, with $H_3(t)=1/4-t/8$ and $H_2(H_1(t))=1/4+t/8$. Each fresh strip has length $1/8$. [Lean branch identity][conjugate]

At sum $S$ each strip has length $2^{-S}$. At the first unequal digit of two heads the intervals $H_a([0,1])=[2^{-a},2^{1-a}]$ have disjoint interiors. The common prefix preserves this, so the $2^{S-1}$ strips cover question-mark length $1/2$.

Write the new labels on the ends of an existing native strip and it still covers the same paper. To get the lengths in the lower row, place those labels on a uniformly graduated ruler and cut fresh paper between the marks.

<!-- page break -->

## Slide the strip

Make a copy of an unmarked strip. Lay it over the original, slide it a known distance $s$, and measure how much still overlaps. For an interval $I$ of length $L$, sliding either way through $|s|\le L$ uncovers $|s|$ of paper. The entire record is

$$
g_I(s)=\operatorname{length}\bigl(I\cap(I+s)\bigr)
=\max(0,L-|s|).
$$

It gives $L$ at slide zero. Every interval of that length gives the same record, wherever it was cut and whichever end Alice touched first.

Averkov and Bianchi study the planar *covariogram*, the area of overlap at every translation. They prove that the record determines a planar convex body up to translation and reflection in a point. Even a triangle gives equal areas for opposite slides, since the two overlaps are translates. When does the body itself coincide with its reflection up to translation?

Their §4 answers this question for a strictly convex body $K$ with $C^1$ boundary. Theorem 4.2 says that $K$ has a centre $c$ with $K=2c-K$ exactly when the determinant of the Hessian of its covariogram is $-1$ at every nonzero point inside its support. For the strip we can see its centre directly. Reflect the interval about its midpoint and the paper falls on itself. A dot at the stopped end would move to the other end.

Give Dido the unmarked native strip from the run. She knows its two possible cuts. From the stop at $1/3$, $(3)$ runs to $1/4$ and $(2,1)$ runs to $2/5$. Align a copy exactly over her strip and slide it by $1/10$. Both possible lengths are shorter than the slide. A zero overlap leaves both histories possible.

Return the copy to full alignment. Choose a positive slide that will distinguish the cuts. Before sliding, pencil in the overlap you expect for each history. One choice is $1/15$. A remaining overlap of $1/60$ identifies $(3)$, whose strip has length $1/12$. If the tips just meet, the history was $(2,1)$, whose strip has length $1/15$. Turning the unmarked strip end for end preserves both its length and every overlap. The measurement identifies the head among the two announced cuts. The cut description gives the stop’s original coordinate. On the loose piece either tip can occupy its place after a reversal. From the slip alone she can draw both strips and predict both outcomes.

On either fresh question-mark strip a slide of $1/15$ from full alignment gives $1/8-1/15=7/120$. Dido can draw this entire overlap graph from the slip alone. On this ruler the length $L=2^{-S}$ and public tail $t$ give the magnitude $Lt$. To write the continued value at positive $t$ she also needs the direction of travel.

Hand Dido her original ledger with the order to correct the magnitude. In the second box she crosses out zero and writes **$1/8$**. She can check that entry against either row.

$$
\left|\frac38-\frac12\right|=\frac18
=\left|\frac58-\frac12\right|.
$$

Asked now for the continued value, she can still say only **$3/8$ or $5/8$**. Which one belongs in the first box is the number she does not know.

<!-- page break -->

## Sources

Marc Kesseböhmer and Bernd O. Stratmann, “On the asymptotic behaviour of the Lebesgue measure of sum-level sets for continued fractions,” *DCDS* 32 (2012), 2437–2451. [Preprint, Fig. 1 and Thm. 1.1, p. 2][levels-fig] · [Journal article][levels-journal]

The comparison at the scissors recalls two ways of using a stick. Descartes has a blind traveller feel a tree's resistance through it. In the example Barad takes from Bohr, a loose grip lets the hand feel the stick itself and a firm grip the obstacle at its tip. [Descartes, *Dioptrics*, First Discourse][descartes] · [Barad, *Meeting the Universe Halfway*, ch. 4, pp. 154–155][barad]

Gennadiy Averkov and Gabriele Bianchi, “Confirmation of Matheron's conjecture on the covariogram of a planar convex body,” *J. Eur. Math. Soc.* 11 (2009), 1187–1202. [Theorem 1.1][overlap-main] · [§4, Theorem 4.2][overlap-sym]

Lean and Rocq check the one-bit handoff, the common repair criterion and the two orders with rational entries. Lean reads the entries in eighths and proves that the terminal pair after any prefix exhausts its stopped value. Rocq evaluates the rational heads. The tolerance bound follows from the two intervals of acceptable entries. From the Landfall repository root, `sh clients/check.sh` replays both `RepairOrders` clients. [Lean handoff][lean-cost] · [Rocq handoff][rocq-cost] · [Lean client](https://github.com/Protonk/landfall/blob/42709e9a0499d0af662cc95e56bf1af614ac74c2/clients/what-must-be-put-right/RepairOrders.lean) · [Rocq client](https://github.com/Protonk/landfall/blob/42709e9a0499d0af662cc95e56bf1af614ac74c2/clients/what-must-be-put-right/RepairOrders.v)

[lean-cost]: https://github.com/Protonk/landfall/blob/03de5e723b0dd9ccd85f067999fe343291bf9fa1/formal/Arithmetic/Continuation/CompleteRecord.lean#L113
[rocq-cost]: https://github.com/Protonk/landfall/blob/03de5e723b0dd9ccd85f067999fe343291bf9fa1/rocq/continuation/CompleteRecord.v#L93
[conjugate]: https://github.com/Protonk/landfall/blob/03de5e723b0dd9ccd85f067999fe343291bf9fa1/formal/Arithmetic/ChangeEvaluation.lean#L41
[levels-fig]: https://arxiv.org/pdf/0901.1787#page=2
[levels-journal]: https://doi.org/10.3934/dcds.2012.32.2437
[descartes]: https://historyofscience101.files.wordpress.com/2013/08/descartes-dioptrique.pdf#page=2
[barad]: https://books.google.com/books?id=4qYorOpfB6EC&pg=PA154
[overlap-main]: https://doi.org/10.4171/JEMS/179
[overlap-sym]: https://arxiv.org/pdf/0711.0572#page=6
