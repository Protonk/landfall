# Reading a rate from successive halvings

The walk by $3/2$ begins with carries `01010`. At the second tick the receiver learns that the rate is at least $1/2$. At the third it learns that the rate is below $2/3$. The fourth leaves those bounds in place. The fifth lowers the upper endpoint to $3/5$.

This continuation starts from the fetched `Gauss-Minkowski` tip `aed82f720ed3e92daf91290f92228ee547f55ff6`. The previous carry section compared two computations of the bounds, one using the multiplier and one using the counts. [Starting account](https://github.com/Protonk/landfall/blob/aed82f720ed3e92daf91290f92228ee547f55ff6/GAUSS-MINKOWSKI.md#the-carry-clock-in-the-same-terms)

## What arrives

Take a rational $1<m<2$. Starting at $x_0=1$, multiply by $m$ and halve the product if it is at least two. On tick $n$ the producer emits the carry $c_n$ and reaches $x_n$. Write $C_0=0$, $C_n=C_{n-1}+c_n$. Python’s `walk_ticks` yields $(x_1,c_1)$ first. In Lean, `arrival m i` is $c_{i+1}$, the carry from `orbit m i`; `read bit N` consumes indices $0$ through $N-1$. The inherited theorem `CarryClock.turns_floor` gives $C_n=\lfloor n\theta\rfloor$ for $\theta=\log_2m$. Its proof uses the logarithm. The rational producer needs only multiplication, comparison and halving. For these rational multipliers `rational_factor` proves that $\theta$ is irrational. [Producer](experiments/counting-extract/carry_clock.py#L25) · [Floor counts and irrationality](formal/Arithmetic/CarryClock.lean) · [Arrival and count identities](formal/Arithmetic/CarryCells.lean#L150)

The **carry-only receiver** gets one bit and the elapsed tick. It can keep growing integers. The **multiplier-aware control** gets $m$ and can compare $m^q$ with $2^p$ before tick $q$. A third computation, `survivors`, simulates the whole history and takes its extrema. These are experimental access rules. A chase which gives Alice the multiplier permits the second computation. There are also three distinct words. Eve’s native address chooses marks in the original pairing. The physical producer emits a carry at every tick. The receiver emits a Stern–Brocot letter about the **rate** only on a strict refinement. On the first five ticks of the example the last two words are `01010` and `100`. [Receiver and controls](experiments/gauss-minkowski/carry_bracket.py)

## What the finite record determines

**Lean.** Let $0\leq\theta<1$ and let the observed bits have cumulative counts $C_n=\lfloor n\theta\rfloor$. For $N\geq1$, write $w$ for the receiver’s word and $[a/b,c/d]$ for its existing Stern–Brocot cell. Then

$$
\frac ab=\max_{1\le n\le N}\frac{C_n}{n},\qquad
\frac cd=\min_{1\le n\le N}\frac{C_n+1}{n},\qquad
bc-ad=1,\qquad b,d\le N<b+d.
$$

Both fractions are reduced. The lower bound is attained at $n=b$ and the upper bound at $n=d$. The true slope lies in $[a/b,c/d)$ and an irrational true slope lies strictly inside. Conversely, any word whose cell contains $\theta$ with this half-open convention and meets these denominator bounds is precisely $w$. The two finite queries, for **any real candidate** $\rho$, are

| What the candidate must do at all $1\le n\le N$ | Exact set |
| --- | --- |
| Keep the rooted residual $n\rho-C_n$ in $[0,1]$ | $[a/b,c/d]$ |
| Give the observed $\lfloor n\rho\rfloor=C_n$ | $[a/b,c/d)$ |

In particular, the upper endpoint fails the floor query at its own denominator. All past counts, and hence all past bits by differencing, can be recovered as $\lfloor na/b\rfloor$ for $n\le N$. The inherited `CarryClock.window` starts with an **installed** rooted reading whose lifted strides are equal. It implies the first query. Passing that query certifies arithmetic range compatibility. Establishing equal strides of a particular reading, a monotone extension, or permission to use it in play requires information about that reading or the rules. [Extrema and candidate sets](formal/Arithmetic/CarryCells.lean#L169) · [Observed counts](formal/Arithmetic/CarryCells.lean#L571) · [Converse](formal/Arithmetic/CarryCells.lean#L437) · [Installed-reading theorem](formal/Arithmetic/CarryClock.lean#L211)

At $N=0$ there is an empty word, an empty transcript and no extrema. Both past-data predicates are vacuous on the reals. The receiver initializes the closed unit cell, with $[0,1)$ as the slope domain for the floor convention. For the physical producer the prior is $0<\theta<1$. Tick one always gives zero and leaves the root cell in place.

### Why the next split is at a known tick

For an interior fraction $p/q$ with $q>0$ in a unimodular cell, the positive integers $bp-aq$ and $cq-dp$ give
$$
q=d(bp-aq)+b(cq-dp)\ \geq\ b+d.
$$
So for $n<b+d$ there is no interior grid line $p/n$. Every slope in the half-open cell has the same floor at $n$. At $b,d$ these floors are $a,c-1$, which explains both attainment and the different endpoint conventions. This argument works directly on the branch’s `SternBrocot.Cell`. [Denominator bound, floor slabs and endpoint counts](formal/Arithmetic/CarryCells.lean#L11)

Put $q=b+d$ and $P=a+c$. On tick $q-1$, the mediant $P/q$ has count $P-1$ since $(q-1)P/q=P-P/q$. Every slope still in the cell has that same count. At tick $q$, carry zero therefore selects the left child and carry one selects the right, including equality with the mediant. The selected child retains the determinant and puts its next mediant beyond $q$. Induction from the root proves the finite-cell theorem. On intervening ticks the forced bit is the difference of consecutive floors at $a/b$. The time $q$ is predictable. For **each** direction Lean constructs a rational multiplier in $(1,2)$ giving exactly the same physical bits through $q-1$ and the requested bit at $q$. The proof places a rational multiplier strictly between the powers of two corresponding to the chosen child’s endpoints. Even the promise of rational production leaves that next direction open. [Update invariant](formal/Arithmetic/CarryCells.lean#L91) · [Waiting and refinement](formal/Arithmetic/CarryCells.lean#L335) · [Two physical continuations](formal/Arithmetic/CarryCells.lean#L506)

`CarryReceiver.observe` keeps the tick and the existing cell. Its four endpoint integers implement the next update. Its dyadic index $j$ and depth $\ell$ cache the address, including leading zeroes. At a silent tick it checks the forced bit and can reject an impossible input. Lean’s `read` assumes a producing stream for its correctness theorems and simply waits on those ticks. The implementation discards each bit after use and keeps no cumulative count. For the control, `threshold_power` identifies a right turn with $2^P\le m^q$. Irrationality excludes equality for a rational $1<m<2$, so the power descent and the receiver choose exactly the same children at the same horizon. [Silent bit](formal/Arithmetic/CarryCells.lean#L232) · [Power comparison](formal/Arithmetic/CarryCells.lean#L580) · [Executable receiver](experiments/gauss-minkowski/carry_bracket.py)

## What the QMF prefix certifies

**Lean.** Take $j=\operatorname{address}(w)$ and $\ell=|w|$. On the closed rate cell the branch’s question-mark function $Q$ has the endpoint values $j/2^\ell$ and $(j+1)/2^\ell$. Monotonicity encloses the images of all closed-compatible candidates between them. For the true irrational rate the inequalities are strict and
$$
\left\lfloor 2^\ell Q(\theta)\right\rfloor=j.
$$
Strict increase follows here by fitting an entire positive-arc cell between two distinct slopes. At depth $s$ the maximum rate-cell width is at most $1/(s+1)$. For eventual resolution, $b+d\leq2^{\ell+1}$ by induction on the word, while $N<b+d$. Thus by tick $2^k$ the receiver has at least $k$ letters. Strict enclosure at every requested depth excludes **every** dyadic value of $Q(\theta)$. The padded $\ell$-bit representation of $j$ is consequently the first $\ell$ binary digits of the true value. Both next digits occur for the same past, by the physical continuation theorem. This is a finite computation for each requested prefix. [Closed enclosure, strict prefix and horizon](formal/Arithmetic/CarryCells.lean#L371) · [Exclusion of dyadic boundaries](formal/Arithmetic/CarryCells.lean#L551)

For a rational synthetic slope the floor rule takes the right child on a mediant tie. At $\theta=1/2$ the subsequent letters give `1000…`. The shared endpoint $Q(1/2)=1/2$ also has expansion `0111…`. A closed candidate enclosure warrants both of its boundary values. The unique-prefix conclusion above concerns the irrational physical rate. The decoder uses integer cell updates throughout. The physical marker still follows $x_n=m^n/2^{C_n}$, while the QMF interval reports information about its fixed logarithmic stride. [Rational equality controls](experiments/gauss-minkowski/test_carry_cells.py)

### The walk by three halves

The carry column gives $c_N$, or the sequence of these bits for the indicated range. The two width columns are $1/(bd)$ in slope and $2^{-\ell}$ in QMF. A dash in the last column means the open continued-fraction digit persists.

| Physical tick $N$ | Carry | Rate address | Closed range bracket | Rate width | QMF width | Digit issued |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 0 | empty | $[0,1]$ | 1 | 1 | — |
| 2 | 1 | `1` | $[1/2,1]$ | $1/2$ | $1/2$ | 1 |
| 3 | 0 | `10` | $[1/2,2/3]$ | $1/6$ | $1/4$ | 1 |
| 4 | 1 | `10` | $[1/2,2/3]$ | $1/6$ | $1/4$ | — |
| 5 | 0 | `100` | $[1/2,3/5]$ | $1/10$ | $1/8$ | — |
| 6 | 1 | `100` | $[1/2,3/5]$ | $1/10$ | $1/8$ | — |
| 7 | 1 | `1001` | $[4/7,3/5]$ | $1/35$ | $1/16$ | 2 |
| 8–11 | 0101 | `1001` | $[4/7,3/5]$ | $1/35$ | $1/16$ | — |
| 12 | 1 | `10011` | $[7/12,3/5]$ | $1/60$ | $1/32$ | — |
| 17 | 0 | `100110` | $[7/12,10/17]$ | $1/204$ | $1/64$ | 2 |
| 29 | 0 | `1001100` | $[7/12,17/29]$ | $1/348$ | $1/128$ | — |
| 41 | 0 | `10011000` | $[7/12,24/41]$ | $1/492$ | $1/256$ | — |
| 52 | 1 | `10011000` | $[7/12,24/41]$ | $1/492$ | $1/256$ | — |
| 53 | 1 | `100110001` | $[31/53,24/41]$ | $1/2173$ | $1/512$ | 3 |

At tick 7 the denominators already specify $7+5=12$ as the next refinement. At tick 12 the binary address places $Q(\theta)$ strictly between $19/32$ and $20/32$. The next cuts arrive at $12+5$, $12+17$, $12+29$ and $12+41$. At tick 53 the true QMF value is strictly between $305/512$ and $306/512$, and $53+41=94$ is the next threshold. The run has consumed 53 physical carries, resolved nine rate letters and closed five CF digits. [Exact transcript generator](experiments/gauss-minkowski/carry_bracket.py) · [Checkpoint and digit-event controls](experiments/gauss-minkowski/test_carry_cells.py)

## When a wrong rate is first exposed

**Lean.** For irrational $\theta$, any real $\rho\ne\theta$ and any positive tick $n$, the residual $n\rho-C_n$ leaves $[0,1]$ exactly when some $p/n$, $p\in\mathbb Z$, is **strictly between** $\rho$ and $\theta$ in either order. Indeed, $n\theta$ is strictly between $C_n$ and $C_n+1$. A failure crosses one of these integer grid lines, and any strictly separating grid line forces a failure. Taking the least positive $n$ gives the least denominator of any strict separator. At that minimum the separator is reduced, since cancellation would give a smaller positive denominator. The theorem includes $\rho=0,1$ and even candidates outside the unit interval. The executable accepts rational candidates. If $\rho=\theta$ there is no exposure. [Per-tick equivalence and least denominator](formal/Arithmetic/CarryCells.lean#L253)

For $m=3/2$ and $\rho=3/5$, tick five gives $C_5=2$ and $5\rho-C_5=1$. The first **floor mismatch** occurs there. At tick 12, $3/5$ is still the upper endpoint. Its mediant with $7/12$ is $10/17$, strictly between the candidate and the true rate. On tick 17 the receiver takes the left child and the residual is $6/5$, the first **closed-range failure**. For $\rho=7/12$, the cell $[7/12,24/41]$ persists through tick 52. Its mediant $31/53$ strictly separates that lower endpoint from the true rate. On tick 53 the receiver takes the right child and $53(7/12)-31=-1/12$. The determinant bound rules out any earlier separator. Irrationality matters to the strict-separator statement. With synthetic $\theta=1/2$ and $\rho=0$ the residual is $-1$ on tick two, although the least denominator strictly between them is three. [First-mediant proof](formal/Arithmetic/CarryCells.lean#L311) · [Exact endpoint regressions](experiments/gauss-minkowski/test_carry_cells.py)

For a recorded comparison on BIDDER’s decimal atom stream, the same entered convergent misses the count at tick 49,005 and survives the closed-range test until about $2.20\times10^{43}$ ticks. [Original comparison and exact inputs](https://github.com/Protonk/landfall/blob/02259ee25f3fe46644204f2968956c276a2243a9/OPEN-QUESTIONS.md#two-verdicts-on-a-bidder-convergent)

## Issuing and resuming continued-fraction digits

Write $\theta=[0;a_1,a_2,\ldots]$ for an irrational rate. Its descent is $0^{a_1-1}1^{a_2}0^{a_3}\cdots$. Initialize an open run of one implicit zero. An arriving **rate letter** on the same side extends that run. The first letter on the opposite side closes it, issues its length and starts a run of length one. The pending length is a lower bound on the next digit. The two possible threshold directions explain why the exact length can first be issued on the turn. A silence or an unfinished block description from `word_of_digits` supplies no turn. For the synthetic tie $1/2$ the observed run convention gives completed digits $(1,1)$, while the terminating floor CF is $[0;2]$. [Block encoder and inverse](experiments/gauss-minkowski/farey_dyadic.py#L255) · [Per-arrival issuer](experiments/gauss-minkowski/carry_bracket.py)

**Lean.** Set $r_i=p_i/q_i$, with $r_0=0/1$, $r_1=1/a_1$. The formal pair $(1,0)$ seeds the usual recurrence. At the stage with endpoints $r_{i-1},r_i$ ($i\ge1$), the true value has numerator and denominator pair proportional to
$$
(p_{i-1},q_{i-1})+u(p_i,q_i),\qquad u=[a_{i+1};a_{i+2},\ldots]>1.
$$
The first stage is the cell $[0,1/a_1]$ after $a_1-1$ zeroes, including the empty word when $a_1=1$. In Lean, `stage θ 0` is this first stage. The next $\lfloor u\rfloor$ rate letters keep $r_i$ fixed and add its integer pair to the older pair each time. The moving pair becomes $(p_{i+1},q_{i+1})$. Interchanging the two roles replaces $u$ with $1/(u-\lfloor u\rfloor)$. The proof constructs these stages by induction from the ordinary CF floor recursion. At tick $q_{i-1}+q_i$ the first such letter points toward $r_i$, closing $a_i$. The mediant at this tick is strictly between $r_{i-1}$ and $\theta$, so the **closed** first exposure of $r_j$ is $q_j+q_{j+1}$ for every $j\ge0$. This includes $0/1$ and, when $a_1=1$, $1/1$. The seed $1/0$ is outside the domain of candidate rates. [Repeated children and stage invariant](formal/Arithmetic/CarryRateDigits.lean#L12) · [Digit closure and convergent exposure](formal/Arithmetic/CarryRateDigits.lean#L123)

**Restoring the open run.** The full rate address and the public tick suffice to resume. Equivalently, save the completed digits, current side and open-run length to recover the address, and keep the physical tick. With a **complete report through known tick $N$**, the side and length can themselves be recovered. Form the shortest word that certifies all the listed digits, including the first letter of the new run. With no digits, start at the root with the implicit zero. The parity of the digit count gives the open side. Let $s$ be the fixed denominator and $v$ the moving denominator in this starting cell. Each further letter that preserves the reported list changes $v$ to $v+s$. Hence the number of further letters is
$$
k=\max\!\left(0,\left\lfloor\frac{N-v}{s}\right\rfloor\right),
$$
and the open length is $1+k$. For example, at tick 12 the complete list $(1,1,2)$ gives shortest word `1001`, fixed denominator 5 and moving denominator 7. There is one additional right letter, recovering `10011`. This use of public time requires the information that **every** closure through $N$ was reported. Lean proves the repeated-cell formula and the unique quotient from the stopping inequalities. Composing them with the alternating-block inverse gives the reconstruction; `from_completed` implements and tests it on complete records. [Run and quotient theorems](formal/Arithmetic/CarryRateDigits.lean#L12) · [Restoration and exact controls](experiments/gauss-minkowski/test_carry_cells.py)

A smaller report can lose a decision even at a common physical tick. At tick 13 the multipliers $55/32$ and $39/32$ give words `11101` and `00101`. A receiver retaining the tick, word length, digit count, latest digit, open side and open length sees $(13,5,3,1,1,1)$ in both cases. Their complete lists are $(1,3,1)$ and $(3,1,1)$ and their next thresholds are 14 and 18. Both receive carry zero at tick 14. The first must issue digit 1, while the second still waits. This separates those specified reports with all their retained data fixed. [Exact rational-multiplier collision](experiments/gauss-minkowski/test_carry_cells.py)

### What a Gauss step costs on each interface

**Lean.** For the multiplier-aware ratios $x,y$ with $1<y$ and $y^k\le x<y^{k+1}$, the digit is $k=\lfloor1/\log_x y\rfloor$ (for the walk $x>y$) and the new rate is $\log_y(x/y^k)=1/\log_x y-k$. Starting at $(2,m)$ and replacing $(x,y)$ by $(y,x/y^k)$ therefore gives the same ordinary CF digits as the causal issuer. Multiplicative independence for the rational physical multiplier makes each remainder nontrivial. For $3/2$ the first five digits cost `counted_fits` nine successful divisions and five terminating loop comparisons, independent of any arrival. The carry receiver issues them on physical ticks 2, 3, 7, 17 and 53. The operation count omits the growing bit cost of rational arithmetic. [Counted-fit correspondence](formal/Arithmetic/CarryRateDigits.lean#L176) · [Multiplier-aware routine](experiments/gauss-minkowski/carry_bracket.py)

**Derivation and exact control.** A return to $[1,m)$ after time zero is exactly a halving. The $j$th such return is at $t_j=\lceil j/\theta\rceil$ with $t_0=0$, by the floor-count identity. The gaps are $a_1$ or $a_1+1$. Between returns the position changes by $m^{t_{j+1}-t_j}/2$, so the induced walk divides by $2/m^{a_1}$ and multiplies by $m$ on falling below one. This gives its reversed orientation and accounts for all intervening physical ticks. For $m=3/2$ the first return times, including the start, are $0,2,4,6,7,9,11,12$ and the first five positions are $1,9/8,81/64,729/512,2187/2048$. [Return-time and orientation controls](experiments/gauss-minkowski/test_carry_cells.py)

## What can continue from the report

The finite QMF coordinate $(j,\ell)$ and the physical tick support reconstruction of the rate cell, replay of every observed count, both compatibility tests and processing of the next actual arrival. A complete, ordered CF digit list through that same tick supports all of these by restoring the open run. QMF here measures resolution of the **stride**. The record says when the next distinction can arrive; its direction comes from the next informative carry. An accelerated description preserves completed observations offline. If Alice can act between carries, her opportunities at those physical ticks must still be provided by the game. [Reproduction and verification](AUDIT-HANDOFF.md#carry-observations-as-rate-cells) · [Evaluating the changes and the remaining continuation](CHANGE-EVALUATION.md)

**One number in place of the record.** The rate width and the QMF width in the table for $3/2$ are twice the least worst-case errors of a single report, scored by distance on the rate and in the question-mark reading. The forced reports are the midpoint of the bracket and $Q$ of its mediant. The midpoint, sent as one reduced fraction, returns the four integers of the cell. A receiver given that fraction, the tick and the later carries holds this receiver’s later cell, at every tick from one of every stream that a stride in $[0,1)$ produces. The mediant is the end that the receiver’s next letter installs, so in the question-mark reading the best present report is the next record. **Lean.** [Hand-over at every tick](OPTIMAL-RECOVERY.md#what-the-fraction-settles-before-the-next-carry) · [When the best report is the next mark](OPTIMAL-RECOVERY.md#one-equation-read-in-each-direction) · [`CarryCellMidpoint.midpoint_forced`](formal/Arithmetic/CarryCellMidpoint.lean#L55) · [`CarryCellMidpoint.decodeCell_midpoint_read`](formal/Arithmetic/CarryCellMidpoint.lean#L23) · [`CarryCellMidpoint.follow_midpoint`](formal/Arithmetic/CarryCellMidpoint.lean#L102) · [`MinimaxReading.fits_forced`](formal/Arithmetic/MinimaxReading.lean#L703)
