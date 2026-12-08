# Which Number Should Dido Send?

Dido has twelve carry bits and may send one exact rational number. Eve starts at 1 and multiplies by the same secret factor $m$, with $1<m<2$, on every tick. If the product reaches or exceeds 2, Eve halves it and Dido hears 1. Otherwise Eve keeps the product and Dido hears 0. Dido writes down the bits as they come in.

$$
0\,1\,0\,1\quad 0\,1\,1\,0\quad 1\,0\,1\,1.
$$

How much can she read from those bits? Let $C_n$ be their running sum after $n$ ticks. Eve’s position is $x_n=m^n/2^{C_n}$. Since $1\le x_n<2$, the rate $\theta=\log_2 m$ in turns per tick satisfies $C_n=\lfloor n\theta\rfloor$. Dido can therefore try a real rate $t$ against her tape. At tick $n$ she needs $C_n/n\le t<(C_n+1)/n$.

The twelve counts are $0,1,1,2,2,3,4,4,5,5,6,7$. The largest lower bound is $7/12$, from tick 12. The smallest upper bound is $3/5$, from the count of 2 at tick 5. Every rate in $[7/12,3/5)$ reproduces all twelve counts, and hence all twelve bits.

*Which fraction would you send?*

Make two candidates from those same edges. First put the fractions over a common denominator and take the number halfway between them. Then go back to the reduced fractions and add their numerators and their denominators separately. Which entry balances the errors at the two edges? If a residual from 0 through 1, including both ends, is allowed, which entry survives either bit at the first split?

**Suppose the recipient wants an estimate of the rate.** She scores a number $z$ by its worst absolute error on that tape. Write $\ell=7/12$ and $u=3/5$. Rates can approach $u$ from below, so

$$
\sup_{\ell\le t<u}|z-t|
=\max\{|z-\ell|,|z-u|\}
=\left|z-\frac{71}{120}\right|+\frac1{120}.
$$

Send $71/120$. Moving away from the midpoint in either direction increases the worst error by exactly the distance moved. This is the classical optimal recovery question of Micchelli and Rivlin. With the observation fixed, Foucart and Liao describe the best estimate as a Chebyshev center of the possible targets.[^recovery]

**Suppose the recipient must keep the number through the next informative tick.** She enters $z$ before hearing the bit. She accepts a residual $nz-C_n$ anywhere in the **closed** interval $[0,1]$. Through tick 12 this allows $[7/12,3/5]$. Throughout the cell of reproducing rates the counts at ticks 13 through 16 are $7,8,8,9$. At tick 17 the rates $7/12$ and $10/17$ give counts 9 and 10, respectively. Either next bit really can arrive. Intersect the earlier closed bounds with $[9/17,10/17]$ or $[10/17,11/17]$. The two surviving intervals are

$$
[7/12,10/17]\qquad\text{and}\qquad[10/17,3/5].
$$

Send their only common point, the mediant $(7+3)/(12+5)=10/17$. Eve used $m=3/2$ to make our tape, a fact Dido never received. The actual count at tick 17 is 9. The entry survives with $17(10/17)-9=1$. Its floor is $\lfloor17(10/17)\rfloor=10$, a forecast of carry $10-9=1$ on a tick that gave 0. The midpoint would leave $127/120$, outside the allowed range.[^tape]

### Dramatis personae

**Dido**, the sender of the fraction. She hears twelve carries. Later she signs for a total and can use a controller's bit to judge its two payments.

**Eve**, the walker. Her multiplier is secret on the carry tape and public in the two-move trial.

**Alice**, the maker of that trial's fixed ruler. Her silent middle mark enters both payments.

## Someone who must keep listening

Hand $71/120$ to a recipient who wants the interval back. Subtract one from the numerator and reduce $70/120$ to $7/12$. Add one instead and reduce $72/120$ to $3/5$. She has recovered both edges from the fraction as received.

This works because the edges $a/b<c/d$ of a carry cell satisfy $bc-ad=1$. The initial pair $0/1,1/1$ has this property, and splitting a pair at its mediant preserves it on both sides. Write the midpoint with numerator $U=ad+bc$ and denominator $V=2bd$. These integers reach the recipient in lowest terms, since

$$
U^2-2acV=(bc-ad)^2=1.
$$

Now $U-1=2ad$ and $U+1=2bc$. Dividing by $V$ gives $a/b$ and $c/d$. The error guarantee came from the position halfway between the edges, an argument valid for any interval. Recovering the edges uses the determinant of these particular neighbors. For $k\ge2$, a zero followed by $k-1$ ones gives $C_n=n-1$ through tick $k$, hence the midpoint $(2k-1)/(2k)$ of $[(k-1)/k,1)$. One exact fraction can require arbitrarily many bits.[^midpoint]

The recipient can even find the next splitting tick from the edges. Any interior cut $p/q$ has $bp-aq$ and $cq-dp$ positive integers, so $q=d(bp-aq)+b(cq-dp)\ge b+d$. The mediant attains equality. For our pair that tick is $12+5=17$. Now cover the clock. Hand her the midpoint just after tick 12 or just after tick 16 of the same walk. In each case she decodes the same interval. Tell her the handoff tick was even and the next bit was zero. Keep the old upper edge on the page. For each handoff, write the bound from the new zero beside it and circle the smaller of the two. With the tick still covered, what is the least upper bound she can guarantee for the rate across both cases?

| Tick at handoff (covered) | Fraction | Next bit | Constraint from the new count | Updated cell |
| ---: | ---: | :---: | :---: | :---: |
| 12 | $71/120$ | 0 | $7/13\le t<8/13$ | $[7/12,3/5)$ |
| 16 | $71/120$ | 0 | $9/17\le t<10/17$ | $[7/12,10/17)$ |

Try $61/100$ after tick 13. It passes the new count of 7, but at tick 5 its count would have been 3. The tape says 2. Thus the edge of the surviving cell is $\min(3/5,8/13)=3/5$. At tick 17 the new bound $10/17$ lies below $3/5$ and becomes the edge. A rule evaluated at $(71/120,0)$ must return the same answer both times. Both handoff ticks are even. With the clock covered either row is possible. Take the larger of their two surviving edges, $3/5$, which rates in the first row approach arbitrarily closely. To enter the exact upper edge she must choose between $3/5$ and $10/17$.[^clock]

Uncover the elapsed tick $N\ge1$. The lower edge $\ell$ reproduces the previous counts, so the recipient can start with $C_N=\lfloor N\ell\rfloor$. She adds each incoming bit, increments the tick, and intersects with the bounds for the new count. This recovers every later cell of the full-tape receiver. The proof uses a rate that generates the stream. The recipient needs only the midpoint, $N$, and the later bits. Making $N$ public is one repair. All the two rows require of any other repair is that it distinguish these occasions.[^follow]

## What did the middle move pay?

Give Dido Eve’s multiplier, $3/2$, and return to two earlier moves of this very walk. Alice has installed a ruler. Its reading $f$ stays fixed, is nondecreasing on $[1,2)$, takes values in $[0,1]$, and reads zero at 1. On a move from $x$ to $y$, Alice pays $f(y)-f(x)$ turns, plus one turn if Eve halved. Dido saved the first payment $\rho=f(3/2)-f(1)$.

At ticks 2, 3, and 4, Eve traces the path

$$
\frac98\ \longrightarrow\ \frac{27}{16}\ \longrightarrow\ \frac{81}{64}.
$$

Dido reads Alice’s mark $A$ at the opening halving. The middle arrival passes in silence. At the closing halving she receives the mark $B$ and the truthful report $H$, “two moves, one wrap.” Write $L=\log_2$. On the record in front of her, $\rho=L(3/2)$, $A=L(9/8)$, and $B=L(81/64)$. Dido can sign for a total of two pieces since

$$
B-A+1=L\!\left(2\,\frac{81/64}{9/8}\right)=L(9/4)=2\rho.
$$

Can she sign for the first payment? For the second?

Install $f=L$ on one dial. Each multiplication pays $\rho$, including the move on which the wrap restores one turn. Beside it install $f=L\circ h$. Leave $h(x)=x$ up to $3/2$ and bend the upper half by setting

$$
h(x)=\frac32+2\left(x-\frac32\right)^2,\qquad \frac32<x\le2.
$$

The upper branch increases strictly from $3/2$ to 2 and joins the identity at $3/2$. Thus $h$ takes $[1,2)$ into itself and fixes 1. The bent ruler is rooted and strictly increasing. It leaves the calibration at $3/2$ and both halving marks untouched. The wrap belongs to Eve’s walk, which is identical on the two dials.

Call the unreported middle reading $M$. It enters one payment as $M-A$ and the other as $B-M+1$. At $27/16$ the bend changes the input to $L$ from $216/128$ to $201/128$. Lowering $M$ by $d=L(216/201)=L(72/67)>0$ costs the first move exactly what it gives the second.[^rival]

| | Logarithmic ruler | Bent ruler |
| --- | :---: | :---: |
| Record in Dido’s hands | $(\rho,A,B,H)$ | $(\rho,A,B,H)$ |
| Reading at the middle | $L(216/128)$ | $L(201/128)$ |
| First payment | $\rho$ | $\rho-d$ |
| Second payment | $\rho$ | $\rho+d$ |

Copy the record from the first row onto a slip and cover the column headings. What could Dido use to tell which ruler issued it?

Any answer computed from that record must be the same in both plays. “Did each move pay $\rho$?” requires **yes** in the first column and **no** in the second. Writing the endpoints to more digits cannot help. They were exact already.[^judge]

## Where to put the second peg

At the opening, a controller arms a peg one saved piece ahead of Alice’s mark. It latches strikes during the forward sweep. At each privately witnessed arrival it credits any endpoint contact before rearming one piece ahead of the **actual held mark**. A bit starts true and clears if a move closes without a hit. Dido hears that single bit at the closing halving.[^armed]

Why does it matter where the second peg is set? Reflect the bend by taking $h_+(x)=2x-h(x)$. The reading $L\circ h_+$ agrees with $L$ on $[1,3/2]$ and increases strictly to 1. Its middle input to $L$ is $231/128$. Put $e=L(231/216)$, so $0<e<\rho$. Its payments are $\rho+e$ and $\rho-e$, with the same endpoints and the same two-piece total.[^upper]

Unroll the dial from $A$. Rearming at the first *strike*, at $A+\rho$, puts the next peg at $A+2\rho$. Alice passes the first peg, continues to $A+\rho+e$, then lands on the second peg at the close. Both pegs score a hit while the second payment is short. Rearming at the middle *arrival* sets the second peg at $A+2\rho+e$, beyond the closing mark by exactly $e$.

For a peg set from the actual departure, a payment $s_i$ hits precisely when $s_i\ge\rho$, since $0<\rho<1$. A true public bit therefore gives Dido two lower bounds. Independently, her endpoint readings and the wrap give her the sum. She now knows

$$
s_1-\rho\ge0,\qquad s_2-\rho\ge0,\qquad
(s_1-\rho)+(s_2-\rho)=0.
$$

Both payments equal $\rho$. Conversely two exact payments each land on their peg. The controller can discard the middle mark once it has placed the second peg. What reaches Dido is the answer to “did every move reach its peg?” With a false bit, even the enriched records of the lower and upper bends agree. Either move could have been the short one.[^settle]

Try another dial with a saved piece of 12 spaces. The controller’s bit says both pegs were reached. A receipt for 24 spaces settles both payments. The receipt now reads 25 spaces. Can Dido certify that a particular move paid more than 12? Could both have done so? Write down payments that support your answers.

### Which ruler passes?

For $1<m<2$ with irrational $\theta=\log_2 m$, fix a set $N$ of departure ticks. Among fixed rooted nondecreasing rulers, the logarithm alone pays its own saved first advance $\rho=f(m)-f(1)$ on every checked move exactly when the departures $\{x_n:n\in N\}$ are dense in $[1,2)$. A missed open interval admits a strictly increasing rival that keeps the logarithm’s first piece and passes every check. Every finite set of departures leaves such a gap. Counting a two-move total as two checks would admit our bent ruler on the very move it underpaid.[^dense]

Why can even separated checks suffice? Unroll the ruler by writing $F(t)=f(2^t)$ for $0\le t<1$ and $F(t+1)=F(t)+1$. A checked move gives $F(t+\theta)=F(t)+\rho$. Approach any $t$ from above by checked departures in log coordinates, translated by whole turns. The right limits $R(t)=F(t+)$ then obey the same identity everywhere. Iterating gives $R(k\theta)=R(0)+k\rho$. Since $R(t)-t$ is bounded and one-periodic, $\rho=\theta$. Thus $R(u)=u+R(0)$ on the dense set $u=k\theta+j$ with $k$ natural and $j$ integral. Such points approach each $t$ from either side, and their right limits bound $F(t)$ by monotonicity. Hence $F(t)=t+R(0)$. The root fixes $R(0)=0$. Even where Eve never lands, Alice’s mark is $\log_2 x$.[^marks]

*Acknowledgment.* An earlier form of this paper appeared as [*Landfall*](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md).

[^recovery]: C. A. Micchelli and T. J. Rivlin, [“A Survey of Optimal Recovery”](https://link.springer.com/chapter/10.1007/978-1-4684-2388-4_1) (1977), pp. 1–54. S. Foucart and C. Liao, [“Optimal Recovery from Inaccurate Data in Hilbert Spaces: Regularize, but what of the Parameter?”](https://arxiv.org/abs/2111.02601) (2021), §1.
[^tape]: Lean checks the [observed bits](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/CellMidpoint.lean#L730), the [reproducing rates](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/CellMidpoint.lean#L811), and the [closed residual test](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/CellMidpoint.lean#L301).
[^midpoint]: On a valid stream at a positive tick, [midpoint_forced](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/CarryCellMidpoint.lean#L55) forces the estimate. On any tape, [decodeCell_midpoint_read](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/CarryCellMidpoint.lean#L23) recovers the four endpoint integers.
[^clock]: The [Lean client](https://github.com/Protonk/landfall/blob/7ac51a764474eb5cbb1c9e03c7bd0361e5159052/clients/optimal-recovery/DidosNumber.lean#L57) checks the two rows against the same walk and rules out every decoder of the fraction and next bit.
[^follow]: For a valid stream, a positive elapsed tick and any number of later bits, [follow_midpoint](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/CarryCellMidpoint.lean#L102) proves equality of the sets of rates kept by the two receivers.
[^rival]: Lean checks the [three arrivals and the legal bent installation](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/ConsecutiveCopies.lean#L167) and [equality of the full return records](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/SilentPassage.lean#L96).
[^judge]: The [client’s endpoint judge](https://github.com/Protonk/landfall/blob/7ac51a764474eb5cbb1c9e03c7bd0361e5159052/clients/optimal-recovery/DidosNumber.lean#L83) takes only the return record. The proof tests it on the two installed rulers above.
[^armed]: The private premise [ArmedFromEachMark](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/MovePassage.lean#L99) requires the forward sweep and the contacts for each peg armed at its own departure.
[^upper]: Lean verifies the [upper installation and middle inputs](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/SilentPassage.lean#L43) and the [positions of the second pegs](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/SilentPassage.lean#L119). The offsets and the two hits under a strike-triggered reset follow by subtraction here.
[^settle]: For a genuine return, an interior piece and correctly armed moves, [return_settled_iff](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/MovePassage.lean#L154) proves that an exact total and a true bit are equivalent to every payment being exact.
[^dense]: Lean checks the [criterion](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/Recognition/DenseStarts.lean#L339) and the [rival on a missed interval](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/formal/Arithmetic/Recognition/DenseStarts.lean#L234). Our $3/2$ qualifies, since $L(3/2)=p/q$ in positive integers would give $3^q=2^{p+q}$.
[^marks]: The [right-limit argument](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/rocq/dense/Forcing.v#L56) and the [squeeze for the assigned mark](https://github.com/Protonk/landfall/blob/e73dfab521cbc1d21f4dedf6e277bd9bdeff486c/rocq/dense/RightLimits.v#L70) are checked in Rocq.
