# Can counted halvings supply Dido’s clock?

On the midpoint-fit `01` record the logarithm is installed in each place it is used: Alice’s transition raises a ratio of marks to a power, the receiver’s reference squares that ratio, and the inserted leg is a power. The clock sitting found no theorem at `974b946` that derives any of these from the permitted computations. This note tests a different source. Let Eve *multiply* her coordinate by one fixed figure and halve it whenever it leaves the binade. The halvings can be counted without any clock. If Alice’s readings advance by equal strides at Eve’s ticks, the count forces the stride to be the logarithm of the figure and forces the readings to be logarithmic wherever Eve stands. The scorer is given no logarithm. The motion and the equal-stride test are **proposed premises**. The present game contains neither. [Maintained proofs](formal/Arithmetic/CarryClock.lean) · [Exact trace](experiments/counting-extract/carry_clock.py) · [Where the earlier logarithms entered](experiments/benford-extract/CompetingClocks.lean)

## The walk and what each party holds

Fix a figure $m$ with $1\le m<2$. From $x_0=1$ put $x_{k+1}=mx_k$ when that is below two and $x_{k+1}=mx_k/2$ otherwise. The second case is a **halving**. Write $C_n$ for the number of halvings in the first $n$ ticks. The operations are multiplication, comparison with two, halving and counting. Lean proves $x_n2^{C_n}=m^n$ with $1\le x_n<2$, so $C_n=\lfloor n\log_2 m\rfloor$. The logarithm appears in that description of the count. Producing the count does not use it. The rational-fit experiment already reads a register this way: its pulse word comes from the halvings of a power of the register, found by integer comparison. [Register readout](experiments/benford-extract/rational_fit.py#L29) · [`orbit_pow`](formal/Arithmetic/CarryClock.lean#L57) · [`turns_floor`](formal/Arithmetic/CarryClock.lean#L79) · [`turns_eq`](formal/Arithmetic/CarryClock.lean#L88)

Alice holds a reading $f$ on the binade with $f(1)=0$ and lifted values in $[0,1]$. It may be any function. It need not come from a finite machine, and nothing is merged in this test. The observer sees her readings at Eve’s positions and the halvings. The **stride** at tick $k$ is $s_k=f(x_{k+1})-f(x_k)+c_k$, where $c_k\in\{0,1\}$ records a halving as one whole turn. Success means that all strides are equal. [`stride`](formal/Arithmetic/CarryClock.lean#L103) · [`Rooted`](formal/Arithmetic/CarryClock.lean#L184)

## The timed form of Dido’s equality

The curve is the unit circle, traversed by Alice’s marker. Its clock places the marker at phase $f(x_k)$ at tick $k$ and moves it uniformly along the lifted arc $s_k$ between ticks. Over $n$ ticks of unit duration the path advances by $2\pi\sum s_k$ in lifted phase, which is its length when no stride is negative, and has energy $\int|\dot z|^2\,dt=4\pi^2\sum s_k^2$. Cauchy–Schwarz gives $n\sum s_k^2\ge(\sum s_k)^2$, with equality exactly when the arcs are equal. For one full traversal of the circle without backtracking in time $T$ this reads $T\int|\dot z|^2\,dt\ge L^2=4\pi A$. Dido’s static equality $L^2=4\pi A$ holds for every clock on the circle. The timed inequality is the form that sees the clock, and it needs something to supply the ticks. The inequality and its equality case are Lean-checked. The translation to the marker’s path is a derivation here. Upstream cites Hurwitz’s Fourier proof and states the static equality. [`energy`](formal/Arithmetic/CarryClock.lean#L139) · [`energy_eq_iff`](formal/Arithmetic/CarryClock.lean#L152) · [Dido’s prerogative](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md?plain=1#L6-L21) · [Hurwitz in the upstream memo](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/memos/STRIP-H1-HURWITZ-CLOSURE.md?plain=1#L333-L336)

The strides telescope to $\sum_{k<n}s_k=f(x_n)+C_n$. The clock-free count is the integer term in this identity. A rooted reading may equal 1. For instance, take $m=3/2$ and a reading that is 0 at the root and 1 above it. After the first tick the sum is 1 and the halving count is 0. Thus the count equals the floor of the sum when $f(x_n)<1$. Hence $C_n^2\le n\sum s_k^2$ for every rooted reading, and on the logarithm $n\sum s_k^2=(n\log_2m)^2$ exactly. A different reading can have smaller energy on a finite window. Over four ticks of $m=3/2$ the affine reading has $\sum s_k^2=5289/4096$, below the logarithm’s $4\log_2^2(3/2)\approx1.3687$, because its reading at the fourth position is smaller. The equality condition, equal strides, is what separates them. [`sum_stride`](formal/Arithmetic/CarryClock.lean#L106) · [`counted_bound`](formal/Arithmetic/CarryClock.lean#L194) · [`log_energy`](formal/Arithmetic/CarryClock.lean#L203)

**The same inequality as a loss.** Suppose a lifted reading is known only to lie between two successive arrivals, and one number is reported for it. Over a run of $n$ ticks with no stride negative, every such pair admits a report within the whole advance over $2n$ exactly when the strides are equal, and no smaller tolerance serves every pair. With two arcs the inequality misses equality by the square of twice what the middle arrival loses to the best report. Equal strides therefore say that each arrival is the best figure between the arrivals before and after it, and the theorem of the next section recovers the reading from that. **Lean.** [One equation, read in each direction](OPTIMAL-RECOVERY.md#one-equation-read-in-each-direction) · [`MinimaxReading.strides_optimal_iff`](formal/Arithmetic/MinimaxReading.lean#L273) · [`MinimaxReading.marks_bound`](formal/Arithmetic/MinimaxReading.lean#L95) · [`MinimaxReading.timed_defect`](formal/Arithmetic/MinimaxReading.lean#L64) · [`MinimaxReading.forced_arrivals_force_log`](formal/Arithmetic/MinimaxReading.lean#L347) · [`MinimaxReading.optimal_arrivals_force_log`](formal/Arithmetic/MinimaxReading.lean#L311)

## Equal strides force the logarithm

**Theorem (Lean-checked).** Let $1\le m<2$ and let $f$ be rooted. If every stride equals $\rho$, then $\rho=\log_2m$ and $f(x_n)=\log_2x_n$ for every $n$. The proof compares $n\rho=f(x_n)+C_n$ with $C_n\le n\log_2m<C_n+1$ for all $n$. Monotonicity and continuity are not used. [`equal_strides`](formal/Arithmetic/CarryClock.lean#L230) · [`rate_unique`](formal/Arithmetic/CarryClock.lean#L174)

If in addition $f$ is monotone on $[1,2)$ and $\log_2m$ is irrational, then $f=\log_2$ on the whole binade, because Eve’s positions are dense. Every rational figure strictly between one and two qualifies. Alice may enter any of them and the forced curve is the same. The logarithm itself passes for every figure. [`clock_identified`](formal/Arithmetic/CarryClock.lean#L351) · [`any_rational_figure`](formal/Arithmetic/CarryClock.lean#L357) · [`rational_factor`](formal/Arithmetic/CarryClock.lean#L263) · [`dense_orbit`](formal/Arithmetic/CarryClock.lean#L292) · [`log_passes`](formal/Arithmetic/CarryClock.lean#L187)

The quantifier is over **all ticks**. Equal strides through $N$ ticks give $f(x_n)=n\rho-C_n$ for $n\le N$, bracket $\rho$ between $\max_{1\le n\le N} C_n/n$ and $\min_{1\le n\le N}(C_n+1)/n$ for $N>0$, and leave the error $f(x_n)-\log_2x_n=n(\rho-\log_2m)$. For $m=3/2$, twelve equal strides give $7/12\le\rho\le3/5$. [`window`](formal/Arithmetic/CarryClock.lean#L211) · [`twelve_ticks`](formal/Arithmetic/CarryClock.lean#L413)

## A succession of lucky wrong figures

Eve keeps the multiplier $m$ fixed. If Alice enters a constant stride $\rho\ne\log_2m$, then $n\rho-C_n$ falls outside $[0,1]$ at some finite tick. For $m=3/2$ the exact trace finds the first such tick for several rational strides. Lean also checks that $7/12$ fails at tick 53. [`wrong_figure_exposed`](formal/Arithmetic/CarryClock.lean#L249) · [`seven_twelfths_fails`](formal/Arithmetic/CarryClock.lean#L425) · [Recorded trace](experiments/counting-extract/carry_clock.py)

| Figure entered | $1/2$ | $3/5$ | $19/32$ | $7/12$ | $24/41$ | $31/53$ | $599/1024$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| First tick exposed | 7 | 17 | 17 | 53 | 94 | 359 | 665 |

After 100 equal strides the bracket is $31/53\le\rho\le55/94$, of width about $2\times10^{-4}$. A rate surviving $N>0$ ticks satisfies $|\rho-\log_2 m|\le 1/N$, so rates that survive increasingly long windows converge to $\log_2 m$. Distance from the limit alone does not order the first failures. For $m=3/2$, $29/50$ is closer than $19/32$ and leaves the allowed interval at tick 12. The latter lasts through tick 16. The table records the first loss of the bound $0\le n\rho-C_n\le1$ using exact power comparisons. [Finite-window controls](audits/astra-benford-integration/finite_windows.py)

The theorem tests one fixed reading $f$ at every tick. With a horizon announced before installation, a rooted, strictly increasing piecewise-linear reading can pass twelve ticks at the rational stride $71/120$. A different reading passes 100 at $5829/9964$. Each fails its next equal-stride test. The knot coordinates and their readings are all rational. Whether Alice may choose a fresh installation for each horizon is a question about the rules of play. [Construction and quantifiers](audits/astra-benford-integration/README.md#one-reading-per-window)

## The clocks already on the record, at the second tick

For $m=3/2$ the first positions are $1,\ 3/2,\ 9/8$, with a halving at the second tick. Equal first strides require $2f(3/2)=1+f(9/8)$. The scorer must compare two exact lifted quantities from one installation. Two copies of its piece on input `1` must equal one whole turn plus its root-relative reading at `001`. The rational-fit trace reads that value from the Python cursor after three native ticks. The gate delivers nothing on `001`. The Lean table `AfterRelease.charge` agrees on the live releases but gives a different value if read at that third layer. In fact two tables can deliver identical real lengths and horizons on every input and give opposite verdicts when their cursors are exposed. [`two_ticks`](formal/Arithmetic/CarryClock.lean#L372) · [Release and cursor witnesses](audits/astra-benford-integration/README.md#what-the-release-gives-the-scorer) · [Which sum can Eve test?](OPEN-QUESTIONS.md#the-next-decision-about-alice-and-eve)

| Reading | First stride | Second stride | Support |
| --- | --- | --- | --- |
| Logarithm | $\log_2(3/2)$ | the same | Lean, `log_stride` |
| Affine $x-1$ | $1/2$ | $5/8$ | Lean, `affine_unequal` |
| Reflected $2(x-1)-\log_2x$ | $1-\log_2(3/2)$ | larger by $1/4$ | Lean, `reflected_unequal` |
| Chord through $(3/2,\log_2\tfrac32)$ | $\log_2(3/2)$ | unequal: equality would need $\log_2(3/2)=4/7$ | Lean, `chord_unequal` |
| Same chord, read from the Python midpoint-fit installation | register $(81/16\ @\ 4)$ | $(128/27\ @\ 4)$, short by $(2187/2048\ @\ 4)\approx0.0237$ turn | Recorded exact trace |

The fitted and zero-charge tables both pass the root-tied three-pulse promises against the same squaring reference. The stationary-peg experiment doubles the issued piece to make the peg for that trial. If the piece is half the root-to-vertex increment and the inserted leg uses the same clock, the contact gap is half its signed midpoint defect, $+\delta$ for the logarithm and zero for the chord and the affine reading. Changing the gate to arm only after the first bit ties the release on `11` at $3/2$. There the zero table reads `010` against `001` from the ratio $7/6$. The cell-aware chord table `cellCharge` passes the same gate and reference. These are Lean-checked controls in the scratch experiment. [`zero_table_fails_away_from_root`](experiments/benford-extract/CompetingClocks.lean#L781) · [`chord_passes_away_from_root`](experiments/benford-extract/CompetingClocks.lean#L800) · [`affine_sound`](experiments/benford-extract/CompetingClocks.lean#L411) · [`fitted_sound`](experiments/benford-extract/CompetingClocks.lean#L392) · [`gap_is_half_defect`](experiments/benford-extract/CompetingClocks.lean#L121) · [`chord_inserted_run`](experiments/benford-extract/CompetingClocks.lean#L481)

When $\log_2m$ is irrational, the long-run mean square of the strides of a monotone rooted reading exists and is at least $(\log_2m)^2$, with equality only for the logarithm. This is a **paper derivation** using irrational rotation. For $m=3/2$ the affine reading has the closed form $\log_2(3/2)-1/(6\ln2)\approx0.344513$ against $0.342181$. A floating-point run over 200,000 ticks reproduces it and gives excesses $0.000198$ for the chord clock and $0.009328$ for the reflected clock. [Mean-square argument and endpoint conditions](audits/astra-benford-integration/README.md#energy-and-machines) · [Recorded run](experiments/counting-extract/carry_clock.py)

## Scoring a replayed cursor

The original gate can issue on `1` and `01`. Even its complete record of optional real lengths and horizons on every tape admits opposite two-tick verdicts. The following experiment adds a report from the represented cursor **on the same installation**. Its internal replays take place between scored ticks. [Release-only obstruction](audits/astra-benford-integration/ReleaseObserver.lean) · [Producer and two decoders](experiments/counting-extract/stride_reports.py)

1. Install one rational `MidpointFit` partition before the walk. Its root cursor carries a bias. Dido retains that cursor and access to the fixed native transition. Eve starts at 1. Each time she multiplies by $3/2$, her walk supplies its actual normalized arrival and halving bit to Dido. The score gives each halving one whole turn.
2. At $3/2$, the existing three-pulse gate on `1` issues the measured difference from the retained root. Dido sends its rational register and carry 0. Publishing this representation is an extra permission. At $9/8$, with carry 1, the same gate is silent on `001`. Dido replays those three native inputs from the saved root, subtracts its stored reading from the arrival register and sends the difference. For a longer window she repeats this operation at the shortest terminating native address of each arrival, including past a prefix where the old gate would stop. All these addresses exist because the walk by $3/2$ stays dyadic.
3. The receiver gets ordered integer rows $(c,a,b,D)$ with $c\in\{0,1\}$ and $a,b,D>0$. A row represents the root-relative **lift** $u=\log_2(a/b)/D$ at arrival. Starting with $u_0=0$, the receiver subtracts successive registers and adds the transmitted carry. For registers $(R,D),(S,E)$ it tests $R^E=S^D$ by integer arithmetic. After the second row this decides $2u_1=1+u_2$. All operands come from the reports. The partition, absolute bias, native endpoint ratios and analytic logarithm stay outside the decoder. Each packet is finite and integer sizes can grow across runs. [Register operations](experiments/benford-extract/FeedbackRegisters.lean) · [Replay and score equivalence](experiments/counting-extract/StrideReport.lean)

Traversing a fraction $t$ of a cell $[a,b]$ adds $t\log_2(b/a)$ to the cursor through `Reading.advance`. The native steps move forward to the specified arrival, so their shares add to the fraction actually covered in each cell. Subtracting the retained root cancels the initial bias. This computes the piecewise-linear chord reading $f(x)$ on that partition, including at intermediate points. The protocol trusts Dido to send reports in order from this execution. [Cursor transition and gate](experiments/benford-extract/rational_fit.py)

The matched trials use the existing refined partition $P_1=(1,5/4,3/2,7/4,2)$ and a separate installation with $9/8$ inserted before play. Both live releases end at vertices and measure $\log_2(3/2)$ or $\log_2(5/4)$ after subtracting that run’s root. Every input starts with `1`, starts with `01`, or gives no issue. Thus discarding the new reading restores identical releases on **every** input, at every common promised horizon. The receiver of the exact reports can distinguish them.

| Installation | Measured $u_1$ | Replayed $u_2$ | Exact two-tick verdict |
| --- | --- | --- | --- |
| $P_1$ | $\log_2(3/2)$ | $\tfrac12\log_2(5/4)$ | Unequal. The first stride exceeds the second by $\tfrac12\log_2(81/80)$. |
| $P_1$ with $9/8$ | $\log_2(3/2)$ | $\log_2(9/8)$ | Equal. The same fixed installation fails at tick three, $27/16$. |

This measures the Python cursor on both trials. A certificate computed by squaring $9/8$ would give the same native answer on both. Correcting a piece before placement would change the operand again. The earlier literal Lean charge table has its own off-gate reading. The separate finite-window controls still pass 12 and 100 ticks on different fixed interpolants and fail at the next tick. [Matched executions](experiments/counting-extract/test_stride_reports.py) · [Measured piece, certificate and correction](experiments/benford-extract/REFINEMENT.md) · [Historical finite windows](audits/astra-benford-integration/finite_windows.py)

### Accuracy from lifted cells

On the same measurements Dido can send only a depth $p\ge0$ and $(c_k,j_{k+1})$ rows, where $j_i=\lfloor 2^p u_i\rfloor$ and $j_0=0$. An endpoint at one whole turn has index $2^p$. Put $B=2^p$. For $u=\log_2 R/D$, membership in cell $j$ is exactly $2^{jD}\le R^B<2^{(j+1)D}$. The producer finds $\lfloor\log_2 R^B\rfloor$ by comparing the numerator and denominator with powers of two, then divides by $D$ rounding down. The verifier can check these inequalities against the private register. The receiver gets only the signed indices and exact carry bits. [Integer cell calculation](experiments/benford-extract/rational_fit.py) · [Half-open cell certificate](experiments/counting-extract/StrideReport.lean)

For $N>0$ the receiver constructs $\tilde s_k=(j_{k+1}-j_k)/B+c_k$ and computes its centered population variance $W$ as a rational. Let $V$ be the variance of the actual strides. Each endpoint remainder $u_i-j_i/B$ lies in $[0,1/B)$ relative to the same root. Subtracting consecutive remainders gives $|s_k-\tilde s_k|\le1/B$. The maintained `sqrt_variance_stable` bounds the change in the standard deviation by the uniform stride error. Applied here, it gives

$$
\max(0,\sqrt W-1/B)\ \le\ \sqrt V\ \le\ \sqrt W+1/B .
$$

The exact certificate consists of the two rationals $W$ and $1/B$. For $N\ge2$ the cell decoder returns **unequal** if $W>1/B^2$ and **unresolved** otherwise. A single stride is trivially constant. Zero variance for $N>0$ is equivalent to equality of all observed strides by `energy_eq_iff`. The common limiting mean $\log_2 m$ follows for every bounded rooted reading from `sum_stride` and the halving count. Centering retains variation that this mean loses and allows each finite trace its own total advance. [Stability and positive-variance certificate](formal/Arithmetic/StrideVariance.lean) · [Four-tick raw-energy control](experiments/counting-extract/carry_clock.py)

At depth 3 both matched installations send `(0,4), (1,1)`. Their opposite exact answers witness genuine ambiguity. At depth 9, $P_1$ sends `(0,299), (1,82)`. The receiver gets $W=1/65536$ and certifies $1/512\le\sqrt V\le3/512$. The inserted installation sends `(0,299), (1,87)` and the cell verdict remains unresolved. Exact equality there comes from the register report. If Dido can refine the reports from one retained window, every strictly positive $\sqrt V$ is detected once $2/B<\sqrt V$. Whether the scorer can request that refinement before its deadline matters even after replay is permitted. [Trace and tests](experiments/counting-extract/test_stride_reports.py) · [Question for the owner](OPEN-QUESTIONS.md#may-dido-report-the-cursor-at-a-silent-gate)

## The machine’s own marks give the other answer

The address test assigns the exact lifted value $j/2^n$ to $1+j/2^n$ at every depth, including the right endpoint $j=2^n$. Monotonicity then forces $f(x)=x-1$ on $[1,2]$. The finite address words themselves name points below 2. The multiplicative test generates its positions by iterating $m$ on $[1,2)$ and compares successive lifted increments after counting the halvings. At $3/2$ the address test prescribes $1/2$, while equal strides for the walk by $3/2$ force $\log_2(3/2)$. On the separate `01` record the signed midpoint comparison involves $(5/4)^2=25/16$ and $1\cdot3/2=24/16$, giving the ratio $25/24$. Dido’s static area and perimeter are the same with either parametrization. [`dyadic_marks_force_affine`](formal/Arithmetic/CarryClock.lean#L436) · [Range of finite marks](formal/Arithmetic/CoordinateReading.lean#L83) · [The frozen departure](AUDIT-HANDOFF.md#frozen-departure-on-midpoint-fit-01)

## A relation closes the walk

If $m^q=2^p$ with $q>0$, every position recurs after $q$ ticks and $p$ turns, so the halvings repeat with period $q$. If $\log_2m$ is irrational, Eve never stands on the root again. Take any machine with finitely many states that advances once per tick and reads nothing else. It reaches one state after two different tick counts $i<j$. Only that state survives the merge. The halvings required after $i$ and after $j$ differ at some later tick, since halvings that repeat would make $\log_2m$ rational. [`relation_closes`](formal/Arithmetic/CarryClock.lean#L493) · [`never_returns`](formal/Arithmetic/CarryClock.lean#L514) · [`periodic_carries`](formal/Arithmetic/CarryClock.lean#L532) · [`finite_machine_merges`](formal/Arithmetic/CarryClock.lean#L573)

This is the elementary case of the arithmetic question. The relation is multiplicative dependence of $m$ and two, decided for rational $m$ by a denominator. It shows the shape asked for: an algebraic relation is equivalent to the walk closing, and without one a finite machine must identify two histories whose continuations differ. It offers no walk whose closure is equivalent to $P(e,\ln2)=0$. [SlideRule’s arithmetic question](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/ETAK.md)

## What is proposed and what the chase already contains

The theorems hold under four premises, none of them a rule of the present chase.

1. Eve’s scored motion is multiplication by one fixed figure with halving. On the tape Eve supplies address bits, and a release ties two readings inside one binade.
2. The halving is observable to the scorer and counted as a whole turn.
3. Success is equal strides at **every** tick. A finite window brackets the stride and leaves the reading free between visited positions.
4. Alice’s reading is rooted with lifted values in one turn, and monotone for the statement on the whole binade.

Premise 1 is the ratio rule for a single ratio. The earlier identifications needed all signed dyadic midpoint defects of a continuous clock, agreement with the squaring reference at every horizon, or a sharp fit to a supplied logarithmic objective. This one needs one figure, a count and one equality condition. Equal strides test Alice’s readings. They are not a contact event, and the actuator results on exact terminal contact are unchanged. [Signed identification](formal/Arithmetic/ClockIdentification.lean) · [`all_pulses_force_ratio`](experiments/benford-extract/CompetingClocks.lean#L519) · [Owner question](OPEN-QUESTIONS.md#does-eves-scored-motion-multiply)

## Reproduce

Build the maintained library with the README procedure. From the repository root, the carry-clock trace checks the walk, brackets, exposures and original installation registers. The rendezvous script replays twelve scratch modules, including the competing clocks. These commands include the file limit and thread count used for verification. [Library verification](README.md#reproduce-the-lean-passes) · [Audit coverage](AUDIT-HANDOFF.md#counted-halvings-and-equal-strides)

```sh
ulimit -n 16384
export LEAN_NUM_THREADS=3
python3 -B experiments/counting-extract/carry_clock.py
sh experiments/benford-extract/check-rendezvous.sh
sh experiments/counting-extract/check-stride-reports.sh
python3 -B experiments/counting-extract/stride_reports.py
python3 -B -m unittest discover -s experiments/counting-extract
python3 -B -m unittest discover -s experiments/benford-extract
python3 -B experiments/benford-extract/rational_fit.py
python3 -B audits/astra-benford-integration/finite_windows.py
```

The stride-report shell script compiles and kernel-replays `ReleaseObserver` and `StrideReport` against the rendezvous objects. The Python assertions exercise the actual midpoint-fit producer, the release-only control, both report formats and the rational certificate. [Verification and coverage](AUDIT-HANDOFF.md#stride-reports-from-the-replayed-cursor)
