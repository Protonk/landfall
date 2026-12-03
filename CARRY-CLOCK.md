# Can counted halvings supply Dido’s clock?

On the midpoint-fit `01` record the logarithm is installed in each place it is used: Alice’s transition raises a ratio of marks to a power, the receiver’s reference squares that ratio, and the inserted leg is a power. The clock sitting found no theorem at `974b946` that derives any of these from the permitted computations. This note tests a different source. Let Eve *multiply* her coordinate by one fixed figure and halve it whenever it leaves the binade. The halvings can be counted without any clock. If Alice’s readings advance by equal strides at Eve’s ticks, the count forces the stride to be the logarithm of the figure and forces the readings to be logarithmic wherever Eve stands. The scorer is given no logarithm. The motion and the equal-stride test are **proposed premises**. The present game contains neither. [Maintained proofs](formal/Arithmetic/CarryClock.lean) · [Exact trace](experiments/counting-extract/carry_clock.py) · [Where the earlier logarithms entered](experiments/benford-extract/CompetingClocks.lean)

## The walk and what each party holds

Fix a figure $m$ with $1\le m<2$. From $x_0=1$ put $x_{k+1}=mx_k$ when that is below two and $x_{k+1}=mx_k/2$ otherwise. The second case is a **halving**. Write $C_n$ for the number of halvings in the first $n$ ticks. The operations are multiplication, comparison with two, halving and counting. Lean proves $x_n2^{C_n}=m^n$ with $1\le x_n<2$, so $C_n=\lfloor n\log_2 m\rfloor$. The logarithm appears in that description of the count. Producing the count does not use it. The rational-fit experiment already reads a register this way: its pulse word comes from the halvings of a power of the register, found by integer comparison. [Register readout](experiments/benford-extract/rational_fit.py#L29) · [`orbit_pow`](formal/Arithmetic/CarryClock.lean#L57) · [`turns_floor`](formal/Arithmetic/CarryClock.lean#L79) · [`turns_eq`](formal/Arithmetic/CarryClock.lean#L88)

Alice holds a reading $f$ on the binade with $f(1)=0$ and lifted values in $[0,1]$. It may be any function. It need not come from a finite machine, and nothing is merged in this test. The observer sees her readings at Eve’s positions and the halvings. The **stride** at tick $k$ is $s_k=f(x_{k+1})-f(x_k)+c_k$, where $c_k\in\{0,1\}$ records a halving as one whole turn. Success means that all strides are equal. [`stride`](formal/Arithmetic/CarryClock.lean#L103) · [`Rooted`](formal/Arithmetic/CarryClock.lean#L184)

## The timed form of Dido’s equality

The curve is the unit circle, traversed by Alice’s marker. Its clock places the marker at phase $f(x_k)$ at tick $k$ and moves it uniformly along the lifted arc $s_k$ between ticks. Over $n$ ticks of unit duration the path advances by $2\pi\sum s_k$ in lifted phase, which is its length when no stride is negative, and has energy $\int|\dot z|^2\,dt=4\pi^2\sum s_k^2$. Cauchy–Schwarz gives $n\sum s_k^2\ge(\sum s_k)^2$, with equality exactly when the arcs are equal. For one full traversal of the circle without backtracking in time $T$ this reads $T\int|\dot z|^2\,dt\ge L^2=4\pi A$. Dido’s static equality $L^2=4\pi A$ holds for every clock on the circle. The timed inequality is the form that sees the clock, and it needs something to supply the ticks. The inequality and its equality case are Lean-checked. The translation to the marker’s path is a derivation here. Upstream cites Hurwitz’s Fourier proof and states the static equality. [`energy`](formal/Arithmetic/CarryClock.lean#L139) · [`energy_eq_iff`](formal/Arithmetic/CarryClock.lean#L152) · [Dido’s prerogative](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md?plain=1#L6-L21) · [Hurwitz in the upstream memo](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/STRIP-H1-HURWITZ-CLOSURE.md?plain=1#L333-L336)

The strides telescope to $\sum_{k<n}s_k=f(x_n)+C_n$. The clock-free count is the integer term in this identity. A rooted reading may equal 1. For instance, take $m=3/2$ and a reading that is 0 at the root and 1 above it. After the first tick the sum is 1 and the halving count is 0. Thus the count equals the floor of the sum when $f(x_n)<1$. Hence $C_n^2\le n\sum s_k^2$ for every rooted reading, and on the logarithm $n\sum s_k^2=(n\log_2m)^2$ exactly. A finite window does not rank readings by this sum. Over four ticks of $m=3/2$ the affine reading has $\sum s_k^2=5289/4096$, below the logarithm’s $4\log_2^2(3/2)\approx1.3687$, because its reading at the fourth position is smaller. The equality condition, equal strides, is what separates them. [`sum_stride`](formal/Arithmetic/CarryClock.lean#L106) · [`counted_bound`](formal/Arithmetic/CarryClock.lean#L194) · [`log_energy`](formal/Arithmetic/CarryClock.lean#L203)

## Equal strides force the logarithm

**Theorem (Lean-checked).** Let $1\le m<2$ and let $f$ be rooted. If every stride equals $\rho$, then $\rho=\log_2m$ and $f(x_n)=\log_2x_n$ for every $n$. The proof compares $n\rho=f(x_n)+C_n$ with $C_n\le n\log_2m<C_n+1$ for all $n$. Monotonicity and continuity are not used. [`equal_strides`](formal/Arithmetic/CarryClock.lean#L230) · [`rate_unique`](formal/Arithmetic/CarryClock.lean#L174)

If in addition $f$ is monotone on $[1,2)$ and $\log_2m$ is irrational, then $f=\log_2$ on the whole binade, because Eve’s positions are dense. Every rational figure strictly between one and two qualifies. Alice may enter any of them and the forced curve is the same. The logarithm itself passes for every figure. [`clock_identified`](formal/Arithmetic/CarryClock.lean#L351) · [`any_rational_figure`](formal/Arithmetic/CarryClock.lean#L357) · [`rational_factor`](formal/Arithmetic/CarryClock.lean#L263) · [`dense_orbit`](formal/Arithmetic/CarryClock.lean#L292) · [`log_passes`](formal/Arithmetic/CarryClock.lean#L187)

The quantifier is over **all ticks**. Equal strides through $N$ ticks give $f(x_n)=n\rho-C_n$ for $n\le N$, bracket $\rho$ between $\max_n C_n/n$ and $\min_n(C_n+1)/n$, and leave the error $f(x_n)-\log_2x_n=n(\rho-\log_2m)$. For $m=3/2$, twelve equal strides give $7/12\le\rho\le3/5$. [`window`](formal/Arithmetic/CarryClock.lean#L211) · [`twelve_ticks`](formal/Arithmetic/CarryClock.lean#L413)

## A succession of lucky wrong figures

A marker that advances by a constant figure $\rho\ne\log_2m$ leaves Eve’s turn at some finite tick: $n\rho-C_n$ falls outside $[0,1]$. For $m=3/2$ the exact trace finds the first such tick for several rational figures. Lean also checks that $7/12$ fails at tick 53. [`wrong_figure_exposed`](formal/Arithmetic/CarryClock.lean#L249) · [`seven_twelfths_fails`](formal/Arithmetic/CarryClock.lean#L425) · [Recorded trace](experiments/counting-extract/carry_clock.py)

| Figure entered | $1/2$ | $3/5$ | $19/32$ | $7/12$ | $24/41$ | $31/53$ | $599/1024$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| First tick exposed | 7 | 17 | 17 | 53 | 94 | 359 | 665 |

After 100 equal strides the bracket is $31/53\le\rho\le55/94$, of width about $2\times10^{-4}$. Better figures survive longer, each is exposed, and their only common limit is $\log_2(3/2)$. This is the sense in which wrong figures can keep succeeding along one curve only. The table is a recorded exact computation with integer comparisons of powers.

## The clocks already on the record, at the second tick

For $m=3/2$ the first positions are $1,\ 3/2,\ 9/8$, with a halving at the second tick. Equal first strides require $2f(3/2)=1+f(9/8)$. In release terms, two copies of the piece delivered on input `1` must make one whole turn plus the reading from the root to the address `001`. The comparison is between Alice’s own readings across the identity $(3/2)^2=2\cdot 9/8$. It is a sum test that needs no catalogue reference. The installed gate arms only the first two layers, so the trace takes the reading at `001` from the installation’s cursor and no release delivers it. [`two_ticks`](formal/Arithmetic/CarryClock.lean#L372) · [Which sum can Eve test?](OPEN-QUESTIONS.md#the-next-decision-about-alice-and-eve)

| Reading | First stride | Second stride | Support |
| --- | --- | --- | --- |
| Logarithm | $\log_2(3/2)$ | the same | Lean, `log_stride` |
| Affine $x-1$ | $1/2$ | $5/8$ | Lean, `affine_unequal` |
| Reflected $2(x-1)-\log_2x$ | $1-\log_2(3/2)$ | larger by $1/4$ | Lean, `reflected_unequal` |
| Chord through $(3/2,\log_2\tfrac32)$ | $\log_2(3/2)$ | unequal: equality would need $\log_2(3/2)=4/7$ | Lean, `chord_unequal` |
| Midpoint-fit installation, split at $3/2$ | register $(81/16\ @\ 4)$ | $(128/27\ @\ 4)$, short by $(2187/2048\ @\ 4)\approx0.0237$ turn | Recorded exact trace |

The last two rows matter because the fitted installation passes the root-tied three-pulse release test, and the chord clock meets the stationary peg when the inserted leg is read on that same clock. The table with every charge zero does both as well. On that record the contact gap equals half the signed midpoint defect of whichever clock reads both legs, $+\delta$ for the logarithm and zero for the chord and the affine reading. A gate armed only after the first bit ties the release on `11` at $3/2$. There the zero table fails at three pulses, `010` against the reference `001` on the ratio $7/6$, and a chord table that knows the cell passes. One release tied away from the root separates the uncorrected table from the chord. It does not separate the chord from the logarithm. These are Lean-checked statements about the existing experiment, now replayed with its other scratch modules. [`zero_table_fails_away_from_root`](experiments/benford-extract/CompetingClocks.lean#L781) · [`chord_passes_away_from_root`](experiments/benford-extract/CompetingClocks.lean#L800) · [`affine_sound`](experiments/benford-extract/CompetingClocks.lean#L411) · [`fitted_sound`](experiments/benford-extract/CompetingClocks.lean#L392) · [`gap_is_half_defect`](experiments/benford-extract/CompetingClocks.lean#L121) · [`chord_inserted_run`](experiments/benford-extract/CompetingClocks.lean#L481) · [`rational_split_not_optimal`](experiments/benford-extract/CompetingClocks.lean#L560)

When $\log_2m$ is irrational, the long-run mean square of the strides of a monotone rooted reading exists and is at least $(\log_2m)^2$, with equality only for the logarithm. This uses unique ergodicity of an irrational rotation and is a **paper derivation**. For $m=3/2$ the affine reading has the closed form $\log_2(3/2)-1/(6\ln2)\approx0.344513$ against $0.342181$. A floating-point run over 200,000 ticks reproduces it and gives excesses $0.000198$ for the chord clock and $0.009328$ for the reflected clock. [Recorded run](experiments/counting-extract/carry_clock.py)

## The machine’s own marks give the other answer

Eve’s tape names dyadic addresses, which are equally spaced in $x$. If a monotone reading places the marks $1+j/2^n$ at phases $j/2^n$ at every depth, it is the affine reading $x-1$. The same equality condition therefore returns whichever coordinate makes the scored motion a rotation: addresses give $x-1$, and a multiplicative walk gives $\log_2x$. On the `01` record the two disagree at $(5/4)^2=25/16$ against $1\cdot3/2=24/16$, the $25/24$ of the frozen departure. Dido’s equality does not prefer the exponential. A multiplicative motion does. [`dyadic_marks_force_affine`](formal/Arithmetic/CarryClock.lean#L436) · [The frozen departure](AUDIT-HANDOFF.md#frozen-departure-on-midpoint-fit-01)

## A relation closes the walk

If $m^q=2^p$, every position recurs after $q$ ticks and $p$ turns, so the halvings repeat with period $q$. If $\log_2m$ is irrational, Eve never stands on the root again. Take any machine with finitely many states that advances once per tick and reads nothing else. It reaches one state after two different tick counts $i<j$. Only that state survives the merge. The halvings required after $i$ and after $j$ differ at some later tick, since halvings that repeat would make $\log_2m$ rational. [`relation_closes`](formal/Arithmetic/CarryClock.lean#L493) · [`never_returns`](formal/Arithmetic/CarryClock.lean#L514) · [`periodic_carries`](formal/Arithmetic/CarryClock.lean#L532) · [`finite_machine_merges`](formal/Arithmetic/CarryClock.lean#L573)

This is the elementary case of the arithmetic question. The relation is multiplicative dependence of $m$ and two, decided for rational $m$ by a denominator. It shows the shape asked for: an algebraic relation is equivalent to the walk closing, and without one a finite machine must identify two histories whose continuations differ. It offers no walk whose closure is equivalent to $P(e,\ln2)=0$. [SlideRule’s arithmetic question](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/ETAK.md)

## What is proposed and what the chase already contains

The theorems hold under four premises, none of them a rule of the present chase.

1. Eve’s scored motion is multiplication by one fixed figure with halving. On the tape Eve supplies address bits, and a release ties two readings inside one binade.
2. The halving is observable to the scorer and counted as a whole turn.
3. Success is equal strides at **every** tick. A finite window brackets the stride and leaves the reading free between visited positions.
4. Alice’s reading is rooted with lifted values in one turn, and monotone for the statement on the whole binade.

Premise 1 is the ratio rule for a single ratio. The earlier identifications needed all signed dyadic midpoint defects of a continuous clock, agreement with the squaring reference at every horizon, or a sharp fit to a supplied logarithmic objective. This one needs one figure, a count and one equality condition. Equal strides test Alice’s readings. They are not a contact event, and the actuator results on exact terminal contact are unchanged. [Signed identification](formal/Arithmetic/ClockIdentification.lean) · [`all_pulses_force_ratio`](experiments/benford-extract/CompetingClocks.lean#L519) · [Owner question](OPEN-QUESTIONS.md#does-eves-scored-motion-multiply)

## Reproduce

Build the maintained library with the README procedure. Then run from the repository root. The first command checks the exact walk, brackets, exposures and installation registers. The second replays twelve scratch modules, including the competing clocks. [Library verification](README.md#reproduce-the-lean-passes) · [Audit coverage](AUDIT-HANDOFF.md#counted-halvings-and-equal-strides)

```sh
python3 -B experiments/counting-extract/carry_clock.py
sh experiments/benford-extract/check-rendezvous.sh
```
