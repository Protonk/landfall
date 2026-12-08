# There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle

## Abstract

Start at 1, repeatedly multiply by $3/2$, and halve whenever the product reaches or exceeds 2. Consider the two successive moves $9/8\to27/16\to81/64$. A strictly increasing scale can measure their combined advance correctly while measuring both individual advances incorrectly. Indeed, a nonlogarithmic scale can survive every comparison between successive halving endpoints.

We construct a game in which the logarithm is recognized without the referee evaluating a logarithm. For a multiplier with irrational logarithmic stride, we prove that the logarithm is the unique rooted nondecreasing scale assigning its first advance to every checked move if and only if the starting positions of those moves are dense. On the $3/2$ walk, one bit of scheduling memory suffices to select returns that force this conclusion, provided the referee can certify that each constituent move paid its due.

Following the arithmetic into continued fractions and Minkowski’s question-mark function, we distinguish the value of a computation from the information needed to continue it, establishing exact memory bounds for finite continuation problems. We return to the circle to compare errors in the affine scale supplied by binary floating-point representation.

The principal mathematical results are formalized in Lean. Together they investigate how arithmetic can pursue arbitrarily fine distinctions while retaining the evidence needed to compare them.

## Working outline

The mathematical baseline is [Landfall at `36b13e7`][baseline], including the recognition audit, alternate-return theorem, and bookmarked Day-error comparisons. This outline develops the agreed conceptual inventory into a reading order. The paper carries the arguments and examples alongside references to their Lean sources.

**Abstract priority.** Use the two moves $9/8\to27/16\to81/64$ on the rooted $3/2$ walk. A strictly increasing scale agrees with the logarithm at both endpoints and reads the middle mark low. The first advance falls short of the original piece $\rho=\log_2(3/2)$ by exactly the amount the second exceeds it. Dido measures $2\rho$ over the pair. [Accepted placement](../PAPER-EXAMPLES.md#cancellation-over-two-moves) · [Checked witness][cancellation]

## I. The circle

### 1. A perimeter, a ruler, and a question

**1.1. Dido buys an island.** Begin with Dido’s oxhide bargain and ask which loop of a fixed length encloses the most land. Then bring in the merchant. Knowing the circumference can disprove an acreage claim without establishing the actual acreage. Recall that Ivan Niven’s *Maxima and Minima Without Calculus* brought Dido to the author. Introduce the isoperimetric inequality through the decision Dido can make. The circle attains equality. Keep the shape of the boundary distinct from any subsequent numbering of it.

**1.2. Put 1 and 2 at the same mark.** Ask where halfway belongs. Preserve both answers: $3/2$ divides the difference equally; $\sqrt2$ divides the ratio equally. The rim supplies a ruler, but joining the endpoints has not selected the scale.

Once the reader has placed both marks, sound the octave from 440 to 880 Hz. Its frequency midpoint, 660 Hz, is a pure fifth above the starting tone. The reader who divides the octave into two equal pitch intervals lands at $440\sqrt2$ Hz, six equal-tempered semitones up. That interval is called a tritone.

**1.3. Try the proposed halfway.** Two multiplications by $3/2$, with a halving on crossing 2, end at $9/8$. Two multiplications by $\sqrt2$ end at 1. One walk passes home and the other lands there. Which placement of the labels makes equal multiplicative steps pay equal pieces of rim?

*How can arithmetic explore indefinitely fine distinctions while retaining enough of each local act to make later comparisons legitimate?* Begin with what these two moves leave available for the next one.

Catherine Bandle gives the merchant’s problem on p. 980 and the co-area formula on p. 983. [Bandle’s article](https://www.ams.org/journals/notices/201709/rnoti-p980.pdf) · [The author’s account of Niven](there-and-back-again-people.md#ivan-niven) · [Additive and logarithmic grids][circle-memo]

## II. The log-circle

### 2. A walk that needs no logarithm table

**2.1. Give Eve the arithmetic.** Fix $1<m<2$. Starting at 1, multiply by $m$ and halve when the product reaches or exceeds 2. Work the first several $3/2$ moves. Record position, halving bit, and accumulated halvings in separate columns. Only afterward introduce

$$
x_n2^{C_n}=m^n,
\qquad
C_n=\lfloor n\theta\rfloor,
\qquad
\theta=\log_2m.
$$

The logarithm describes a walk already running.

**2.2. Rational multipliers and irrational strides.** Revisit the parity proof for $\sqrt2$. Its defining equation also explains the two-move return. For the rational multiplier $3/2$, an exact return would require $3^q=2^{p+q}$. Prove that every rational multiplier strictly between 1 and 2 has irrational stride. Dido will need this result for the bookmark ratios in §§12.4–5.

**2.3. Visiting an arc.** Place arrivals 12, 41, and 53 of the $3/2$ walk on the two sides of the seam. Use two visits in one small cell to prove that an irrational stride brings Eve arbitrarily close to every mark, from any later departure. This earns the near returns needed in §10.

**Reader exercise. Which fifth comes home?** Hold a 440 Hz reference tone. On a twelve-tone equal-tempered keyboard, go up seven semitones twelve times, dropping an octave whenever the note reaches or exceeds 880 Hz. Repeat on a tone generator using Eve’s pure fifths, beginning $440\to660\to495$ Hz. Predict each ending before sounding it against the reference. Which gives a steady unison? Can the reader count the beats in the other and use the walk to decide whether it finished sharp or flat?

On paper, twelve keyboard fifths cover $12\cdot7$ semitones, exactly seven octaves. Eve’s twelfth arrival is higher than her start by the frequency ratio $r=(3/2)^{12}/2^7=531441/524288$, the *Pythagorean comma*. Her final tone is about 446 Hz, giving about six beats per second against 440 Hz. A reader can reproduce both verdicts by counting keys and comparing $3^{12}$ with $2^{19}$. [Baez on Pythagorean tuning](https://math.ucr.edu/home/baez/tuning_book/) · [Hear beats between two tones](https://www.animations.physics.unsw.edu.au/jw/beats.htm)

**2.4. What did we leave on the line?** Let $T(x)=x+1$ and $D(x)=2x$. Discover $DT=T^2D$ by doing the operations, then name $BS(1,2)$. On the base-two circle, 1 and 2 coincide but their translates 2 and 3 do not. Addition needs a representative on the line. Establish the lift as retained information, not a decorative second drawing; return to that fact when a receiver inherits only a message.

*Formal anchor:* [`CarryClock`][carry-clock], especially the orbit identity, turn counts, rational-multiplier irrationality, and dense orbit.

### 3. Dido keeps the first piece

**3.1. How Dido checks a move.** Alice proposes one rooted nondecreasing reading $f:[1,2)\to[0,1]$. Dido retains $\rho=f(m)-f(1)$. A move $x\to y$ with halving bit $c$ pays

$$
s=f(y)-f(x)+c.
$$

Dido receives Alice’s two issued marks and this move’s halving bit. She compares the directed piece with $\rho$. This rule asks whether the motion can calibrate the whole ruler. The student can uncover the native labels on the board and compare powers to refute a proposed reading at a chosen label. Dido must find her evidence in the moves she is given.

**3.2. Eight and ten, or nine and nine.** On the sixteen-notch hoop, labels $1,3/2,9/8$ at notches 0, 8, 2 give advances of eight and ten spaces. Moving the middle label to notch 9 gives nine and nine. At any fixed notch the two walks give the same two-move passage count. At notch 9 only the second walk has reached the watcher by the first tick. Develop the passage-count interpretation from Bandle’s co-area discussion. Let the watcher at notch 9 hand over only the final tally of one passage. Can the next observer tell whether it came by the first tick? What else could the watcher have recorded to settle it?

**Give Alice the keyboard.** Eve keeps taking pure fifths. At each arrival Alice records the highest equal-tempered key at or below Eve’s pitch. This gives the fixed nondecreasing reading $f(x)=\lfloor12\log_2 x\rfloor/12$. Place the twelve keys on the even notches of the 24-notch hoop, two quarter-tone spaces per semitone. Reconstruct the first five marks. On paper, the key at $x$ is the largest integer $j$ with $2^j\le x^{12}$. What can a partner certify given only the first piece, the two return endpoints, and the report “two moves, one wrap”?

The writer’s check is $0,14,4,18,8$. The partner can certify 28 spaces in all. Uncovering notch 18 verifies two payments of 14. How long will that keep happening if Dido checks every move from the root? [The 24-notch card](../PAPER-READER.md#give-a-first-reader-this-record)

**3.3. The same perimeter, a different pace.** Give each multiplication one unit of time and travel uniformly along the rim within each tick. In turns the energy is $\sum s_k^2$. For a fixed total advance over $n$ ticks, derive

$$
n\sum s_k^2-\left(\sum s_k\right)^2\ge0,
$$

with equality precisely for equal advances. Separate the circle’s static equality from this timed equality. The notch-9 scale passes the local test without becoming logarithmic.

**3.4. Announce the recognition theorem.** For irrational logarithmic stride, the starting positions of the checked moves must be dense, and that condition is sufficient, to leave only the logarithm among the allowed fixed scales. Give the reader two things to try before the descent. Order the issued marks for $9/8$ and $3/2$, then lift the first by one turn. Bracket the unvisited $\sqrt2$ between visited labels and ask what knowing their readings could buy. Point directly to the order-and-density proof in §10. Use the descent to ask how a controller can certify the silent move in §11.2, what Dido can hand over to compare two past errors in §12, and how the binary scale supplies the first guess in §13.

**3.5. Give a partner two bookmarks.** Play two hands with the root tick covered. One more H lets the listener give back the opening slip. One more G makes her wait. Ask what she would need to see to tell whether both moves of the first H paid the same piece.

*Formal anchors:* [`CarryClock.stride`, `energy`, and `energy_eq_iff`][carry-clock]; the exact recognition statement in [`DenseChecks`][dense-checks]. The circular-path interpretation receives its own paper derivation.

## III. The descent

### 4. A number, its address, and its possible continuations

**4.1. Descend by binary choices.** Repeated bisection of $[1,2)$ gives a word, a named dyadic point, and a remaining interval. Keep all three visible in the notation. Equal spacing at every binary address selects the affine reading $x-1$.

**4.2. A correct answer that is not a promise.** At `011`, the point is $11/8$, whose first fractional logarithmic bit is 0 because $(11/8)^2<2$. The interval $[11/8,3/2)$ straddles $\sqrt2$, so the answer for all continuations is undecided. Appending `00` changes no named point but makes the smaller interval lie below $\sqrt2$. Give the reader a definite point answer, a withheld promise, and then an earned promise.

**4.3. The machine has already laid out a scale.** Write a positive normal binary float as $x=2^ku$. Its exponent and fraction field supply the coarse reading $k+(u-1)$. Introduce Day’s defect

$$
D(u)=\log_2u-(u-1).
$$

Present Kahan’s magic square root as a first-guess puzzle. How did it give him three significant bits before the first Newton step? Distinguish his square root from reciprocal square root and save the explanation of the constant for the return. [Kahan’s recollection, p. 79][kahan]

*Anchors:* [`CarryClock`’s dyadic-mark rigidity][carry-clock], [`CoordinateReading`][coordinate-reading], and the `011` encounter in [the retained-mark experiment][retained-marks]; Coonen for the square-root history and Day for the coarse logarithm.

### 5. The same scrap, read twice

**5.1. Cover the remainder.** Cut maximal squares from the $5\times2$ and $5\times3$ rectangles. Stop at the common $2\times1$ strip, with records $(2)$ and $(1,1)$. At tail zero both records evaluate to $1/2$; the actual common tail $1/2$ gives $2/5$ and $3/5$. Introduce continued-fraction notation only after the reader has used the remainder.

**5.2. A head is an operation.** Express one step as $F_a(u)=1/(a+u)$. A completed finite fraction supplies a terminal tail; an interrupted head still has a place for what arrives next. Show how the head carries an interval of possible tails to an interval of possible values, reversing its orientation at each step. Connect square counts with runs of left and right choices in a mediant descent.

**5.3. Decode the counts into binary states.** Finish the rectangles, obtaining $(2,2)$ and $(1,1,2)$. Start in state zero and switch before writing the binary place at each cumulative count. With completion declared, hold the last state:

$$
(2,2)\mapsto0.011000\ldots_2=3/8,
\qquad
(1,1,2)\mapsto0.100111\ldots_2=5/8.
$$

Name Minkowski’s question-mark function. These are binary expansions of new values, not binary expansions of $2/5$ and $3/5$ themselves.

**5.4. Descend in one coordinate and evaluate in another.** Pair mediant cells with dyadic cells. Derive the evaluated digit action

$$
H_a(t)=\frac{2-t}{2^a},
\qquad
Q(F_a(u))=H_a(Q(u)).
$$

Use the free tail to explain both composition and the remaining interval of uncertainty. Return to the covered strip: silence supplies no instruction to write the current binary state forever.

*Formal anchors:* [`SternBrocot`][stern-brocot] and [`ChangeEvaluation`][change-evaluation], including digit conjugacy, composition, and the two half-valued heads.

### 6. Read the stride from the halvings

**6.1. Cover Eve’s multiplier.** Give the receiver `01010` and the elapsed ticks. From $C_n\le n\theta<C_n+1$, obtain the bounds $1/2\le\theta<2/3$, then $1/2\le\theta<3/5$. Tick four contains a real halving but no refinement of the interval. Distinguish a physical event from new information.

**6.2. The next informative question.** Introduce the neighboring fractions $a/b<c/d$ with $bc-ad=1$. Their mediant provides the next cut, at tick $b+d$. Explain why no smaller denominator lies strictly between them. The receiver knows when the next distinction can occur; the arriving carry supplies its direction.

**6.3. Three clocks on one computation.** Relate the physical carry tape, the mediant refinement word, and the completed continued-fraction digits. Five ticks have produced `01010`, but only the refinement word `100`; its last run remains open. Later opposite-side letters close digits. Read those refinement letters as binary places of $Q(\theta)$, not as the position of Eve or a verdict on Alice’s scale.

**6.4. Two observers disagree correctly.** Test $3/5$ on the $3/2$ walk. At tick five it predicts a halving Eve does not make, but its rooted residual equals 1 and remains allowed by the closed-turn test. The latter first fails at tick 17. Then use $7/12$ and tick 53 to make the root count matter. Briefly contrast a restarted window, whose fresh starting mark changes what the same count can reject.

Return to Alice’s keyboard. Read the convergents $3/5$, $7/12$, and $31/53$ as taking 3 of 5, 7 of 12, or 31 of 53 equal steps per octave to approximate a pure fifth. For the paper exercise the lifted key number after $n$ pure fifths is $\lfloor12n\theta\rfloor=7n+\lfloor n\log_2 r\rfloor$, with $r$ the comma from §2.3. Comparing integer powers gives $1<r^{51}<2<r^{52}<4$. Thus Alice pays seven semitones on each of the first 51 moves and eight on move 52. The rooted carry observer first rejects $7/12$ on tick 53. Ask the reader to identify what each observer counted.

*Formal anchors:* [`CarryCells`][carry-cells], [`CarryRateDigits`][carry-digits], and [`FreshWindows`][fresh-windows].

**6.5. A ruler from one rounded lap.** Keep the seven-key lap, the exact replay and the two half-notch losses. Compare the consecutive grids at 12 and 13 bits. Cut the lap at the wrap and count the ranks between stored and exact landings. Bracket each unknown label between exact landmarks. The regular-polygon comparison bounds their largest gap and later counts the openings in a tally column. The low-bit prediction is conditional.

### 7. One near return, two waiting times

**7.1. Suppose the odd numbers were gone.** Let the reader find the first atoms among the positive even numbers. Exhibit $36=2\cdot18=6\cdot6$, then index the atoms directly as $4j+2$. Losing unique factorization has not cost random access to this sequence.

**7.2. Make a rate from the sequence.** Concatenate the decimal atoms to form $\theta=0.261014182226\ldots$. Distinguish that decimal stream from the carry stream with cumulative counts $\lfloor n\theta\rfloor$. Use a hundred-digit decimal enclosure to certify the continued-fraction digits needed for the example. Apply the counting condition of Copeland and Erdős to $4j+2$ to prove normality and hence irrationality. [Copeland and Erdős, p. 857][copeland-erdos]

**7.3. Give each observer a stopping condition.** Enter $12791/49005$. The observer waiting for the first wrong predicted carry stops at 49,005. The observer waiting for the residual to leave the closed interval $[0,1]$ waits until $q_9+q_{10}\approx2.20\times10^{43}$. Explain the 39-digit next partial quotient through the long unresolved run the reader now understands. End with the information learned at the near return, not with the size of the number.

Use Euclidean division on the two rational endpoints of the decimal enclosure to recover the tenth partial quotient. The determinant and integer comparisons give the two stopping times. [Appendix B](THERE-AND-BACK-AGAIN.md#the-two-waiting-times-7) · [Lean exposure theorem][carry-digits]

### 8. What can cross a handoff?

**8.1. Hand over the wrong summary.** Return the two rectangle heads to the reader, now in question-mark coordinates. Both terminal values are $1/2$, but their actions are $1/2-t/4$ and $1/2+t/4$. Append digit 2 and ask whether the new value exceeds half. The same old message now owes opposite answers. A number answering the present question need not describe the operation still pending.

**8.2. Hand over a number that remembers.** After twelve $3/2$ ticks, hand over $71/120$ in lowest terms. Adding and subtracting one from its numerator recovers the endpoints $3/5$ and $7/12$. With the tick and later carries the receiver resumes. Derive the midpoint as the best worst-case absolute-error report, then contrast the mediant when the question is survival at the next cut. The report’s arithmetic and the question being asked both matter.

**8.3. Find the exact cost of the handoff.** Frame a completed head by its digit sum $S$, using cuts in a row of $S$ positions. Show why distinct cut masks have a separating late query. A deterministic fixed-length message that gives the receiver her only access to the head needs at least $S-1$ bits. Sending the mask attains the bound. Fix the appended digit at 2 and announce a menu of $t$ distinct prefix lengths from 1 to $S-1$ before the handoff. The shortest message that serves any later choice from that menu has $t$ bits. Contrast this handoff with a circuit allowed to reread its input.

**8.4. Return to the running walk.** State the autonomous finite-state carry-prediction obstruction with its access rule. Contrast a bounded state with the receiver’s growing integer record, and a private count with a public tick. Recall the line representative from $BS(1,2)$: forgetting is judged by the next permitted operation, not by the brevity of the surviving name.

*Formal anchors:* [`ChangeEvaluation`][change-evaluation], [`CarryCellMidpoint`][carry-midpoint], [`CircuitInterface`][circuit-interface], [`PrefixParity`][prefix-parity], [`ContinuationMenu`][continuation-menu], and [`CarryClock.finite_machine_merges`][carry-clock].

## IV. Back to the circle

### 9. Putting the observations together

Open with Dido checking the first and third moves of the $3/2$ walk. What can these two checks establish together? Give the reader the two payments to subtract in §9.3.

**9.1. Hear Bowen’s question.** Color alternate generations of a binary tree and count the black proportion through each generation. The two subsequences tend to $2/3$ and $1/3$ although every local report is unambiguous. Use this elementary example to introduce Bowen’s actual averaging construction and its invariance requirement, then the binary-tiling obstruction in the passage the old manuscript used. Keep the tree calculation and Bowen’s theorem distinct.

**9.2. Ask what kind of combination Dido needs.** Recover the old demon’s productive question: how can individually meaningful reports be used together? Neither a canonical average nor a distribution over Alice’s errors is required for the present recognition argument. The retained root, the order of the marks, and the common piece provide another means of combination.

**9.3. Let the reader transport a comparison.** Equal payments on $1\to3/2$ and $9/8\to27/16$ imply

$$
f(9/8)-f(1)=f(27/16)-f(3/2).
$$

The gap between the departures equals the gap between the arrivals. Neither gap was itself a checked move. This is the first step back from scattered local observations to a constraint on the whole circle.

*Anchors:* Bowen, *Density in Hyperbolic Spaces*, §2.1, equation (2.5), and §2.3.1; the comparison chains in [`DenseChecks`][dense-checks]. Bowen supplies the question about aggregation, not a computational obstruction or a premise of recognition.

### 10. Why only the logarithm remains

**10.1. State the recognition theorem.** Fix a multiplier with irrational $\theta=\log_2m$ and a set of checked move indices. Among fixed nondecreasing readings $f:[1,2)\to[0,1]$ with $f(1)=0$, the logarithm is the only reading whose checked advances all equal its first piece **if and only if the checked starting positions are dense in $[1,2)$**.

**10.2. Prove sufficiency in three stages.** Lift Alice’s marks by the accumulated halvings. Use order to pass to checked starts just above or below a desired position and chain the equal payments. First, bounded discrepancy over arbitrarily many hops fixes the piece at $\theta$. Second, bracket the target between two chains from translated orbit landmarks. The slack in payments and the gaps to checked starts give the finite bound used in §11.3. Third, monotonicity squeezes every unvisited point between visited ones. Identify each stage’s hypotheses where it is used; continuity of Alice’s scale is not assumed.

**10.3. Build the rival, not just the warning.** Begin with a scale equal to the logarithm through $m$ and bent above it. Every halving lands below $m$, so every total between post-halving endpoints agrees. In the abstract’s two moves, $9/8$ and $81/64$ both lie below $3/2$. Lowering the reading at $27/16>3/2$ shortens the first advance by exactly what the second gains. For the full converse, write $f=\log_2+e$. Show how the translated tents cancel in the move error $e(y)-e(x)$ for every start $x$ outside the missed interval. A single bump in that interval could still change a move ending there.

**10.4. Read the quantifiers back into the game.** Every other move can recognize; long totals alone cannot. One committed wrong scale eventually fails, while a finite horizon allows different rivals. Put the dependent control $m_*+\log_2m_*=2$ beside the theorem as a compact test of what it actually uses: its stride is irrational and recognition applies despite the explicit relation.

*Formal anchors:* [`DenseChecks.dense_checks_force_rate`, `dense_checks_force_marks`, `dense_checks_force_reading`, `gap_admits_rival`, and `recognizes_iff_dense`][dense-checks]; [`DependentControl`][dependent-control]. The full forcing and rival arguments remain in the paper, not only in a declaration index.

**10.5. Spend the comma.** Return to the last note in §2.3. Count the twelve payments and seven wraps. Fit the twelve arrivals among the native sixteenths on the writer’s 46-space ruler and ask which finer midpoints still need checking.

### 11. Choose checks that can be carried out

Ask how Eve can force a checked departure in every open arc when Alice may append as many silences as she likes. Point to Appendix C for the game.

**11.1. Call at a sound.** On the $3/2$ walk, Eve can call every other return by flipping one bit at each witnessed halving. Explain why the walk makes the called openings dense in $[1,3/2)$. Name G and H for the one-move and two-move returns. Dido will use the same tags to compare Day errors.

**11.2. Settle the call.** Suppose the controller receives a private arrival signal and may hold the marker at closure. Copy the retained piece from the actual departure, credit endpoint contact, and rearm from the held arrival. Each hit supplies a lower bound. If the controller reports “all reached” and the total equals the promised number of pieces, each move paid one piece. Replay the lower bend, logarithm, and upper bend through $9/8\to27/16\to81/64$. Their totals agree, and only the logarithm reaches both pegs. If every called return settles, the alternate-call theorem forces the fixed admissible reading to be logarithmic.

**11.3. Stop after finitely many checks.** State what a finite record earns: a refutation, an enclosure, or an error bound controlled by coverage and comparison tolerance. Give the finite-tolerance argument in the paper and distinguish it from the exact infinite recognition statement. Carry the same commitments across the handoff rather than resetting the scale.

Lean checks the alternate-return implication. The finite-tolerance estimate has a paper proof. [`HalvingVisits`][halving-visits] · [`MovePassage`][move-passage] · [`SilentPassage`][silent-passage] · [`DenseReturns.alternate_calls_force_reading`][dense-returns] · [Finite estimate][finite-returns]

### 12. Later news about an earlier error

Open at the handoff after G–H–H. Dido has named both bookmarks and saved a lower bound of $19/256$ on their log span. Either bookmark could still win. How can hearing one more H settle which had the larger Day error when both marks are already behind her? [Accepted section lead](../PAPER-EXAMPLES.md#what-dido-learns-after-a-handoff)

**12.1. Return to Day’s line with a new question.** Dido no longer asks only whether a scale passes. She retains two witnessed halving occurrences and asks which has the greater defect $D(x)=\log_2x-(x-1)$. Derive

$$
D(v)-D(u)=\log_2(v/u)-(v-u).
$$

The task is a comparison of two advances. At consecutive witnessed returns, G selects the opening and H the closing.

**12.2. Make a handoff that remains useful.** Dido knows the public multiplier $3/2$ and joins at an unknown halving position $x$. Her incoming data here are the G/H tags. They supply rational factors $3/4$ or $9/8$ and bounds on the original opening through $1\le ax<3/2$, where $a$ is the running product. At the second bookmark she freezes its factor $b$. Later reports narrow the original $x$. Integer power comparisons enclose the logarithmic span of this known ratio. Alice’s installation supplies no input to the bookmark calculation. Specify the names and rational state that pass to the next receiver.

**12.3. Let the fourth report answer the old question.** Work the G–H–H handoff, where $b=243/256$, $x\in[4/3,3/2)$, and the answer is undecided. The next H gives $x<1024/729$, so

$$
x-bx<\frac{52}{729}<\frac{19}{256}\le\log_2(256/243).
$$

The first bookmark wins using the logarithmic lower bound already saved. For the verifier, joining at rooted arrival 11 or 42 gives the same three tags, the same handoff and the same exact log span. The first bookmark wins from arrival 11 and the second from arrival 42. Dido hears only the tags since joining. [The two rooted histories][opposite-histories]

**12.4. Explain why an answer eventually arrives.** Future return visits narrow the original-position interval, and power comparisons narrow the logarithmic interval. The two distinct positions have a rational difference. Their larger-to-smaller ratio is rational and strictly between 1 and 2, so its binary logarithm is irrational by Proposition 2.2. The advances cannot tie. Prove eventual decision.

**12.5. How long can two records agree?** With the second bookmark fixed at the G–H–H closing, use Proposition 2.2 for $256/243$ to place the tie away from every rational cut. Run a reference strip from the tie. Its first different tag determines the earliest verdict. For any proposed deadline the tie still sits between two rooted openings that agree that far and have opposite winners. Revisit the two observers in §7 and specify what Dido is waiting to separate here.

**12.6. Give each opening one vote.** Count the seven rows across and the ten columns down. Widen the sheet to find the 24-column rectangle. Use the polygon count for the halving-report clock, then choose disjoint groups of columns and count their strokes in finite blocks. The mean on a sufficiently wide sheet eventually exceeds any proposed average.

*Formal anchors:* [`DayComparison`][day-comparison], [`BookmarkReceiver`][bookmark-receiver], [`HalvingBookmarks`][halving-bookmarks], and [`BookmarkTrace`][bookmark-trace]. The [current worked comparison][day-account] supplies the no-uniform-deadline argument to be incorporated into the paper.

### 13. The first guess, seen again

**13.1. Put the two scales back on the same circle.** Equal binary-address spacing selects $u-1$; equal multiplicative advances, checked at dense starts, select $\log_2u$. The affine reading is useful because it preserves real structure, not because it is secretly exact. Interpret Day’s defect as the distance between those readings. Give its maximum at $u=1/\ln2$ its analytic explanation, now that the reader can also compare defects operationally.

**13.2. Erase the hexadecimal constant.** Return to the numerical trick. In an exact logarithmic coordinate, reciprocal square root negates and halves a reading. For a positive normal binary float, let $I$ be its integer-reinterpreted encoding and $B$ the encoding of $1.0$. Bias removal, negated halving, and bias restoration give the coarse instruction

$$
B-\frac{I-B}{2}=\frac{3B}{2}-\frac I2.
$$

The reader can now reconstruct the sign, the shift, and an untuned offset. Integer rounding and the tuned low bits receive their own explanation. Revisit Kahan’s square-root construction separately; use Coonen for history and Day for the reciprocal-square-root analysis.

**13.3. Refine rather than perform a second miracle.** Explain the role of Newton refinement and why tuning depends on the error being optimized and the refinement that follows. Connect this choice to the earlier distinction between the midpoint and the mediant: “best” requires a specified question.

**13.4. Return the chalk.** Give the reader the two [board tasks](../PAPER-READER.md). On the 24-notch hoop, place the labels, run Eve, and let someone else try Dido’s verdict. On a blank hoop, answer the visitor who thinks Alice could move an unvisited label. The reader should be able to give the sufficiency proof unaided, from equal payments to the rate, the visited marks, and the whole scale. Then ask why the rejected affine scale nevertheless gave the machine a useful first guess. With both answers on the same circle, let the reader choose a further comparison, say what they must retain to make it legitimate, and carry it out or name the observation still missing.

*Anchors:* [`CarryClock`][carry-clock] for the two spacing rules; [`DayComparison.strict_maximum`][day-comparison] for the defect; [Coonen][coonen] and [Day][day] for the numerical constructions and refinement.

## Appendices carried by the paper

### A. Statements and their formal counterparts

Provide a compact concordance from each paper theorem, counterexample, and executable specification to its qualified Lean declaration. Include the reading and observation conventions needed to interpret those statements: endpoint choices, tick indexing, return tags, terminal tails, and retained occurrence identities. Keep geometric derivations, classical source results, paper corollaries, and formal theorems identifiable at their points of use. Pin the release, toolchain, and dependencies and include the build, audit, and kernel-replay commands.

### B. Finite certificates and worked records

Collect the exact inputs and short certificates for the $3/2$ traces, rectangle continuations, two waiting times in §7, communication collision, and G–H–H–H bookmark handoff. For each printed record, give a hand-checkable certificate or an exact executable specification, and identify the maintained Lean examples where present. Give direct source passages for Bandle, Bowen, Coonen, and Day. No mathematical step required by the paper is delegated to a development memo that will be archived.

### C. Give Eve a counter

Alice and Eve append nonempty finite blocks of calls and silences. On her $j$th turn Eve writes $j$ consecutive calls, whatever Alice has written. Apply the long-run theorem at irrational stride. Each run condition is open and dense in the topology of finite prefixes. Use their intersection to explain why the recognizing schedules are comeagre and identify the Banach–Mazur game. Lean checks recognition from arbitrarily long runs and the category result. Telgársky supplies the classical game correspondence. [`CheckSchedules`][check-schedules]

[baseline]: https://github.com/Protonk/landfall/tree/36b13e753373fa3e449b5026ec38e2ab0fd75eac
[circle-memo]: https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/BNHA/SirNighteye/DONT-BELIEVE-ME-JUST-WATCH.md
[carry-clock]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryClock.lean
[dense-checks]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/DenseChecks.lean
[cancellation]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/ConsecutiveCopies.lean#L167-L184
[coordinate-reading]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CoordinateReading.lean
[retained-marks]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/RETAINED-MARKS.md#the-digit-at-011
[stern-brocot]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/SternBrocot.lean
[change-evaluation]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/ChangeEvaluation.lean
[carry-cells]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryCells.lean
[carry-digits]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryRateDigits.lean
[fresh-windows]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/FreshWindows.lean
[copeland-erdos]: https://users.renyi.hu/~p_erdos/1946-01.pdf#page=1
[carry-midpoint]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryCellMidpoint.lean
[circuit-interface]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CircuitInterface.lean
[prefix-parity]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/PrefixParity.lean
[continuation-menu]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/ContinuationMenu.lean
[dependent-control]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/DependentControl.lean
[check-schedules]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CheckSchedules.lean
[halving-visits]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/HalvingVisits.lean
[move-passage]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/MovePassage.lean
[silent-passage]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/SilentPassage.lean
[dense-returns]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/DenseReturns.lean
[finite-returns]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/ALTERNATE-RETURNS.md#what-finitely-many-successful-returns-certify
[day-comparison]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/DayComparison.lean
[bookmark-receiver]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/BookmarkReceiver.lean
[halving-bookmarks]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/HalvingBookmarks.lean
[bookmark-trace]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/BookmarkTrace.lean
[opposite-histories]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/BookmarkTrace.lean#L42-L48
[day-account]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/DAY-ERROR-COMPARISON.md#no-uniform-report-deadline
[coonen]: https://0x5f37642f.com/documents/CoonenFunParts.pdf
[kahan]: https://archive.computerhistory.org/resources/access/text/2023/09/102803612-05-01-acc.pdf#page=79
[day]: https://arxiv.org/abs/2307.15600
