# Comparing Day errors at two retained positions

## A control with a polynomial relation

Let $L(x)=\log_2 x$. On $[1,2]$ the function $(x-1)+L(x)$ is continuous and strictly increasing, with endpoint values 0 and 2. It takes the value 1 at a unique $m_*\in(1,2)$. Put $\theta_*=L(m_*)$. If $\theta_*$ were rational, $m_*=2-\theta_*$ would be a rational multiplier strictly between 1 and 2. The rational-multiplier theorem makes its binary logarithm irrational. Thus $\theta_*$ is irrational, while $X+Y-2\in\mathbb Q[X,Y]$ vanishes at $(m_*,\theta_*)$. The polynomial takes value $-2$ at $(0,0)$. [Landfall.DependentControl.existsUnique_multiplier](formal/Arithmetic/DependentControl.lean#L18) · [Landfall.CarryClock.rational_factor](formal/Arithmetic/CarryClock.lean#L263) · [Landfall.DependentControl.stride_irrational](formal/Arithmetic/DependentControl.lean#L33) · [Landfall.DependentControl.polynomial_relation](formal/Arithmetic/DependentControl.lean#L47)

On this same walk, checks of individual moves recognize the logarithm among rooted nondecreasing readings exactly when the checked starts are dense. Take any finite state space, one initial state, a fixed transition applied once per multiplication and an output determined by the current state. No external tick, coordinate or carry enters the transition. Two histories reach one state and need different carries at a common future offset. At least one prediction is wrong. Both conclusions specialize the existing theorems using $\theta_*$’s irrationality. Continuity, strict increase and the rational-multiplier theorem supply all the arithmetic needed here. [Landfall.DependentControl.recognizes_iff_dense](formal/Arithmetic/DependentControl.lean#L57) · [Landfall.CarryClock.finite_machine_merges](formal/Arithmetic/CarryClock.lean#L573) · [Landfall.DependentControl.no_carry_predictor](formal/Arithmetic/DependentControl.lean#L61)

## The handoff and the request

On the multiplication chase an occurrence identifies an arrival the players actually witnessed or retained. Suppose two occurrences in the same binade have been identified and ordered, $u<v$. Their names here denote the analyst’s coordinates. At a completed return on the $3/2$ walk Dido holds Alice’s opening and closing marks, the original measured piece and G/H. She may keep identified earlier marks. The proposed controller also publishes its “all reached” bit, after arming a copy of the piece at the opening and at each private move closure. The legal return request compares the lifted endpoint difference with one or two copies and reads that bit if supplied. A silent closure gives Dido no new public mark. [ReturnRecord and its test](formal/Arithmetic/MovePassage.lean#L124) · [Public reports](SILENT-MOVES.md#counting-between-two-encounters) · [What the controller publishes](PASSAGE-AT-A-SILENT-MOVE.md#the-private-arrival-acknowledgement)

There is a separate, fixed-precision experiment with a stronger handoff. At announced precision $p$ it retains the run, native prefix from a known root, named dyadic position and actual placed mark. After committing the new arrival, Dido may select an earlier occurrence **on this run** and read the displacement word of the held marks. The verifier checks it against the native displacement. In the separately initialized affine-power construction the integer implementation proves that word correct for every eligible pair. This grants a cell for the logarithmic advance at the announced precision. Keeping a label or passing an endpoint test in the chase gives different data. [Native record and order of requests](RETAINED-MARKS.md#what-dido-measures) · [Landfall.AffinePower.mark_displacement](formal/Arithmetic/AffinePower.lean#L117)

For two witnessed halving occurrences on the same rooted $3/2$ run, the owner permits keeping both identities and refining the comparison with later public tags. For arbitrary silent occurrences the outstanding question is how the pair is identified and which bounds its record earns. [Halving-pair protocol](#comparing-any-two-witnessed-halvings) · [Owner decision](OPEN-QUESTIONS.md#which-two-advances-may-dido-compare)

## Two silent moves with opposite answers

For $D(x)=L(x)-(x-1)$ the verifier has the identity $D(v)-D(u)=(L(v)-L(u))-(v-u)$. A positive difference selects $v$, a negative one selects $u$, and zero means a tie. Equality of two issued Alice marks or of two rounded words does not certify that tie. [Landfall.DayComparison.advance_difference](formal/Arithmetic/Bookmarks/DayDifference.lean#L7)

| Move on the $3/2$ walk | Carry | Log advance | Affine advance | Larger Day error |
| --- | ---: | ---: | ---: | --- |
| $1\to3/2$ | 0 | $\theta$ | $1/2$ | Arrival |
| $81/64\to243/128$ | 0 | $\theta$ | $81/128$ | Departure |

Here $\theta=L(3/2)$. The integer comparison $2^9\,2^{16}\le3^{16}<2^{10}\,2^{16}$ gives $9/16\le\theta<10/16$, enough for both strict verdicts. Every judge of the projected pair (carry, logarithmic advance) would have to give opposite answers on $(0,\theta)$. [Landfall.DayComparison.four_bit_stride](formal/Arithmetic/DayComparison.lean#L38) · [Landfall.DayComparison.two_move_witness](formal/Arithmetic/DayComparison.lean#L47) · [Landfall.DayComparison.no_carry_advance_judge](formal/Arithmetic/DayComparison.lean#L74)

**The chase distinguishes these occurrences.** The first move calibrates the piece from the root. The second leaves a witnessed halving at tick 4. With the logarithmic installation the opening marks themselves satisfy $0=L(1)<L(81/64)$. A receiver joining later need not have the root record. Neither silent arrival sends her an endpoint mark. She can even infer the second sign retrospectively from the next two reports, H at tick 6 and G at tick 7. If H opens at $x$, it closes at $9x/8$. The following G requires $9x/8\ge4/3$, whence the affine advance $x/2\ge16/27$. The integer inequality $3^{17}<2^{27}$ gives $\theta<10/17<16/27$. This inference identifies the first move of that H once G arrives. Scoring a demand at the silent arrival would require an earlier witness. [Landfall.DayComparison.silent_decrease_of_HG](formal/Arithmetic/DayComparison.lean#L126) · [Report timing](SILENT-MOVES.md#counting-between-two-encounters)

## A comparison Dido can make at closure

Retain the opening of a witnessed return and identify its closing arrival when G or H is delivered. The only request to the sender is the ordinary closing report. Dido answers which of **these two** positions has the larger Day error by a local lookup. On the $3/2$ walk the answer is **opening on G, closing on H**. It needs neither an inspection of the marker between reports nor a numerical measurement at closure. [Landfall.DayComparison.return_comparison](formal/Arithmetic/DayComparison.lean#L94)

| Report | What the report certifies about opening $x$ and closing $y$ | Sign of $D(y)-D(x)$ |
| --- | --- | --- |
| G | $4/3\le x<3/2$, $y=3x/4$ | $\theta-1+x/4<5/8-1+3/8=0$. |
| H | $1\le x<4/3$, $y=9x/8$ | $2\theta-1-x/8>2(7/12)-1-(4/3)/8=0$, using $3^{12}>2^{19}$. |

The log advance here is the difference on $[1,2)$ between the identified positions. A return’s lifted advance includes one additional whole turn. The strict inequalities exclude a tie for either tag. Dido can associate the verdict with retained occurrences even when Alice’s scale is wrong, because the tag refers to Eve’s multiplications.

## Comparing any two witnessed halvings

Dido can join the rooted $3/2$ walk at any witnessed halving. She calls that occurrence the first bookmark and later selects a distinct witnessed halving as the second. The request is which **bookmarked occurrence** has the larger Day error. She carries the two names and her rational calculation across handoffs. Each subsequent public G/H report may refine the answer for that same pair. The growing integers belong to Dido. Eve’s toggle, Alice’s readings, calls to settle and peg actions have no role in this calculation. [Owner decision](OPEN-QUESTIONS.md#which-two-advances-may-dido-compare) · [Executable handoff](formal/Arithmetic/Bookmarks/Receiver.lean#L67)

Let $x$ denote the unknown first opening. Start with $a=1$ and $[L,U)=[1,3/2)$. Multiply $a$ by $3/4$ on G and by $9/8$ on H. The endpoint just heard is $y=ax$. Since $1\le y<3/2$, intersect the old interval with $[1/a,(3/2)/a)$. Every intersection bounds the **original** $x$. For example H gives $[1,4/3)$, and a subsequent G tightens it to $[32/27,4/3)$. [Update](formal/Arithmetic/Bookmarks/Receiver.lean#L20) · [Endpoint and enclosure invariant](formal/Arithmetic/HalvingBookmarks.lean#L183) · [H–G regression](formal/Arithmetic/BookmarkTrace.lean#L9)

At the second bookmark freeze $b=a$. The selected endpoints are $x$ and $bx$. In increasing coordinate order their native span lies in $[|b-1|L,|b-1|U)$ and their logarithmic span is $\log_2 r$ for $r=\max(b,1/b)$. Dido bisects $[0,1)$ for this log. At a midpoint $p/q$ she keeps the upper half exactly when $2^p\le r^q$. The implementation makes eight splits at selection and one more per later report. Each report also updates $a,L,U$. When the native upper bound is at most the log lower bound, the larger coordinate wins. When the log upper bound is at most the native lower bound, the smaller coordinate wins. Otherwise the answer is `undecided`. For $b<1$ the **first** bookmark is the larger coordinate. [Bisection and decision](formal/Arithmetic/Bookmarks/Receiver.lean#L32) · [Frozen record](formal/Arithmetic/HalvingBookmarks.lean#L257) · [Finite-prefix soundness](formal/Arithmetic/HalvingBookmarks.lean#L317)

For the convergence proof, future halving endpoints visit every open subinterval of $[1,3/2)$. Visits near 1 push the lower bound $1/a=x/y$ towards $x$. Visits near $3/2$ push the upper bound $(3/2)/a=(3/2)x/y$ towards $x$. The intersection retains both bounds even when the visits occur far apart. The log interval halves in width at each refinement. A repeated coordinate at distinct ticks would make a positive integer multiple of the irrational $\log_2(3/2)$ an integer. The two coordinates are therefore distinct and both lie in $[1,3/2)$, giving $1<r<2$. Rootedness makes the selected endpoints, their native span and $r$ rational. The binary log of this $r$ is irrational, so the two spans differ. Their shrinking intervals eventually separate on every legal pair. Ticks, coordinates and density enter this proof only on the verifier’s side. [Post-halving density](formal/Arithmetic/HalvingVisits.lean#L44) · [Opening width](formal/Arithmetic/HalvingBookmarks.lean#L217) · [Tie exclusion](formal/Arithmetic/HalvingBookmarks.lean#L308) · [Eventual decision](formal/Arithmetic/HalvingBookmarks.lean#L357)

### A fourth report decides an earlier pair

[Accepted placement of the handoff example](papers/there-and-back-again/PAPER-EXAMPLES.md#what-dido-learns-after-a-handoff)

Bookmark the opening and the closing of G–H–H. The two names in the handoff are `opening` and `GHH closing`. Dido already knows that the log span between them is at least $19/256$. The next H tells her more about where she joined the walk.

| Public tags since joining | $a$ | Bounds on the first opening | Frozen $b$ | Bounds on the log span | Answer |
| --- | ---: | --- | ---: | --- | --- |
| G | $3/4$ | $[4/3,3/2)$ | | | |
| G–H | $27/32$ | $[4/3,3/2)$ | | | |
| G–H–H, hand off | $243/256$ | $[4/3,3/2)$ | $243/256$ | $[19/256,5/64)$ | Undecided |
| G–H–H–H, resume | $2187/2048$ | $[4/3,1024/729)$ | $243/256$ | $[19/256,39/512)$ | First bookmark |

**The first bookmark wins using the log bound already in the handoff.** At report four, H gives $x<1024/729$. With $b=243/256$ still frozen, the two bookmarks satisfy

$$
x-bx=\frac{13}{256}x<\frac{52}{729}<\frac{19}{256}\le\log_2(256/243).
$$

The log gain from $bx$ to $x$ exceeds the native gain, so $D(x)>D(bx)$. The receiver’s ninth bisection lowers the upper log edge from $5/64$ to $39/512$. The verdict uses only the lower edge, which both cells share. Lean checks that updating just the opening bounds in the saved state already returns `first`. The independent cut $52/729<1/14<\log_2(256/243)$ also follows by integer arithmetic from $2\cdot243^{14}<256^{14}$. [Verdict with the saved log cell](formal/Arithmetic/BookmarkTrace.lean#L66) · [Resumed and uninterrupted states](formal/Arithmetic/BookmarkTrace.lean#L20) · [Integer certificate](formal/Arithmetic/BookmarkTrace.lean#L29)

**Verifier’s check of the delay.** Join at rooted arrival 11 or 42. Lean’s `Halves n` means the move from $x_n$ to $x_{n+1}$ halves, so `Halves 10` and `Halves 41` witness these two arrivals. Both openings produce G–H–H and the identical handoff calculation. At arrival 11 the native span of the selected pair is below $1/14$ and the first bookmark wins. At arrival 42 the span exceeds $7/93$, an upper bound for $\log_2(256/243)$, and the second wins. The upper log cut follows from $256^{93}<2^7\cdot243^{93}$. Even exact knowledge of this log would leave three public tags ambiguous. The next H is the first sufficient report on the worked run. The trace prints the rooted coordinates in its verifier section. [Halving convention](formal/Arithmetic/HalvingBookmarks.lean#L42) · [Opposite rooted histories](formal/Arithmetic/BookmarkTrace.lean#L42) · [Executable trace](experiments/retained-reading/BookmarkHandoff.lean)

Run from `formal/` after `lake build`.

```sh
lake env lean --run ../experiments/retained-reading/BookmarkHandoff.lean
```

### No uniform report deadline

**Written corollary.** Fix the instruction to bookmark the opening and the G–H–H closing. For every $N\ge0$, two witnessed openings on the rooted walk give identical public tags through those three returns and the next $N$, yet opposite bookmarks win. The Lean termination theorem gives a finite decision time for each actual pair. The following argument rules out a common deadline for any sound receiver joining with this tag-only record. [Pointwise termination in Lean](formal/Arithmetic/HalvingBookmarks.lean#L357)

The G–H–H openings form exactly $[4/3,3/2)$. G takes that interval into $[1,9/8)$, and the next H takes it into $[9/8,81/64)$, still below the $4/3$ cut for G. On this whole interval the second bookmark is $bx$ with $b=243/256$. Thus

$$
D(x)-D(bx)=\log_2(256/243)-\frac{13}{256}x,
\qquad x_* = \frac{256}{13}\log_2(256/243).
$$

The first bookmark wins below $x_*$ and the second above it. The witnesses at rooted arrivals 11 and 42 put $x_*$ strictly inside the interval. Since $256/243$ is rational and strictly between 1 and 2, its binary logarithm is irrational. Multiplication by $256/13$ preserves irrationality. [Return map](ALTERNATE-RETURNS.md#a-deadline-in-heard-halvings) · [Opposite rooted witnesses](formal/Arithmetic/BookmarkTrace.lean#L42) · [Rational-multiplier theorem](formal/Arithmetic/CarryClock.lean#L263)

After any prefix $w$ the current opening is $a_w x$, with $a_w$ the product of its rational G and H factors. The next tag changes at $a_w x=4/3$. For fixed $N$, the finitely many prefixes of length less than $3+N$ therefore contribute only rational cuts $4/(3a_w)$. Choose an open interval about $x_*$ inside the G–H–H interval avoiding every such cut. Successive comparisons with $4/3$ give every opening in that interval the same first $3+N$ tags. Post-halving density supplies an actual rooted opening on each side of $x_*$. The bookmark choices, all tags heard since joining and the exact log span agree. A receiver giving either verdict by that deadline would give the same verdict for both, although their winners differ. The witness openings may depend on $N$. [Post-halving density](formal/Arithmetic/HalvingVisits.lean#L44)

## Fixed-precision marks and silent occurrences

In the native experiment let $M=2^p$, and let $k$ be the certified displacement word, so $k\le M(L(v)-L(u))<k+1$. Dido has the native dyadic difference from the two retained names. If $M(v-u)<k$, select $v$. If $k+1\le M(v-u)$, select $u$. Otherwise the cell alone leaves the comparison open, including the possibility of equality. On the actual five-bit affine-power installation, appending 1 to `0111` goes from $23/16$ to $47/32$. The measured displacement word is `00000`, whereas $32(v-u)=1$. The open upper edge certifies that the error decreased. No finer remeasurement is used. [Landfall.DayComparison.compare_displacement_word](formal/Arithmetic/DayComparison.lean#L16) · [Landfall.DayComparison.retained_decrease](formal/Arithmetic/DayComparison.lean#L145)

For a pair involving an arbitrary silent occurrence on the multiplication chase, identifying the arrival and earning bounds for its native and logarithmic spans remain separate questions. A general Alice installation supplies her issued differences. The H–G inference above uses the first silent move of an identified H. The owner’s new ruling covers two witnessed halvings. [Silent-move example](#two-silent-moves-with-opposite-answers) · [Owner decision](OPEN-QUESTIONS.md#which-two-advances-may-dido-compare)

## Transfer to the control and a bracket for the maximum

If the same G/H bit is supplied on the control, the immediate consecutive-return lookup works there too. Write $r=m_*$. The checked bounds $10/7<r<51/35$ imply $r^2>2$ and $3r(r-1)<3(51/35)(16/35)=2448/1225<2$. Every post-halving opening $x$ lies in $[1,r)$, and the next halving comes within two moves. On G the change in error is $\theta_*-1+x(1-r/2)<1-r^2/2<0$. On H use $x<2/r$ and $y=r^2 x/2$ to obtain $D(y)-D(x)=2\theta_*-1-x(r^2/2-1)>(2-3r(r-1))/r>0$. Both substitutions use $\theta_*=2-r$. This transfer is a derivation from the checked bounds and the stated report rule. [Landfall.DependentControl.multiplier_bounds](formal/Arithmetic/DependentControl.lean#L72)

Write $c=1/\ln 2$. For $0<u<v$, $D(u)\le D(v)$ certifies $u<c$ and $D(v)\le D(u)$ certifies $c<v$. A certified tie brackets $c$ strictly between them. Lean proves both implications by bounding $\ln v-\ln u$ strictly between $(v-u)/v$ and $(v-u)/u$. The tie $D(1)=D(2)=0$ brackets $c$ inside the binade, and every other positive point has strictly smaller error. [Landfall.DayComparison.bracket_peak](formal/Arithmetic/DayComparison.lean#L162) · [Landfall.DayComparison.strict_maximum](formal/Arithmetic/DayComparison.lean#L196) · [Pinned manuscript on the maximizer](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L44-L48)

The consecutive G/H endpoint tests on $3/2$ all give the larger error at the **larger coordinate**. Their smaller coordinate is below $4/3$ in both cases. Applying the comparison implications to those verdicts yields lower bounds only. To shrink a two-sided bracket, suppose play can identify and retain visits in three disjoint, ordered bins in the middle half of the current bracket, and can certify strict comparisons for unequal errors there. Compare neighbouring pairs. Strict increase up to $c$ and strict decrease thereafter allow at most two points of equal error, so at least one pair separates. With successive certified enclosures the two comparisons can be refined in parallel, even if one pair ties. An increase discards everything through the lower edge of the smaller point’s bin. A decrease discards everything from the upper edge of the larger point’s bin. Each step leaves at most three quarters of the old width. This conditional procedure uses named visits, certified bin edges and permission to refine those same comparisons. Orbit density alone supplies visits. A fixed announced precision can leave overlapping cells.

Finite play with these comparisons gives certified brackets. Even a tie at distinct endpoints places the maximizer strictly between them. A finite bracket does not identify a retained occurrence as the exact maximizer. Nested brackets of vanishing width specify a limit. The analytic name $1/\ln 2$ comes from the extremum calculation. The comparison identity and the conditional bracket argument apply on the control or any other walk supplying those observations. The $e/2$ identity first matters when interpreting **the affine reading at the maximizer** as a particular walk’s stride, $c-1=L(e/2)$. [Landfall.DayComparison.exp_half_stride](formal/Arithmetic/DayComparison.lean#L207)
