# Conceptual areas for the teaching paper

Two tasks should be within reach unaided by the last page. Hand another person Dido’s record and let them find the limit of her verdict. Then take a blank hoop and teach why passing every check from dense starts forces one fixed scale to be logarithmic, even at a label Eve never visits. The intermediate objectives give practice for those two performances. [Reader’s board tasks](../PAPER-READER.md) · [Formal baseline at Landfall `36b13e7`][repo]

## The circle and the scale: where is halfway?

**Challenges.** Joining 1 to 2 specifies where the numbers wrap, not how much rim lies between any two labels. A diagram with $\sqrt2$ already opposite the join quietly answers the question. A diagram with $3/2$ there can just as quietly suggest that the affine scale is a mistake rather than the answer to a different question.

**Learning objective.** Given an unlabeled hoop, place the halfway mark first by equal differences and then by equal ratios. Defend both placements and say which operation each makes uniform.

**Affordances.** Leave the student’s first label, $3/2$, on the board. Let Eve try it twice: $1\to3/2\to9/8$, after one halving. The student who predicted a return was right about passing home and wrong about landing there. Their own mark now poses the equation $r^2=2$. The [frozen circle memo][circle] supplies the useful distinction: the equal spacing of the machine’s numbers need not be equal spacing on the logarithmic scale.

## Eve’s walk: an irrational multiplier can come home

**Challenges.** “Irrational rotations are dense” is easy to misapply: the multiplier is not the angle. Conversely, describing the walk as a rotation in log coordinates before the reader has run it makes it sound as though Eve needs a logarithm table.

**Learning objective.** Run Eve’s multiplication and halving rule from 1. Decide exact return by testing whether $m^q=2^p$ is possible. On the $3/2$ walk, place arrivals 12 and 53 just after the seam and arrival 41 just before it. Then show how to get within any prescribed distance on either side of the seam from any starting phase.

**Affordances.** The usual even-numerator, even-denominator proof earns its keep twice. It establishes that $\sqrt2$ is irrational; then the very equation used in the proof brings Eve home in two moves. Meanwhile the rational multiplier $3/2$ cannot return: it would require $3^q=2^{p+q}$. On the board, the irrational multiplier produces the periodic walk and the rational multiplier produces the dense one. [Walk, turn count, and irrational stride][walk]

At tick 12 the position is $3^{12}/2^{19}=531441/524288$. At tick 53 it is $3^{53}/2^{84}$, closer still to 1. To earn *arbitrarily* close, divide a turn into $N$ equal cells and put the first $N+1$ phases in them. Two share a cell. Their positive tick difference gives a hop of size $d<1/N$ in one direction around the hoop, and irrationality gives $d>0$. Starting from any arrival, take that hop $\lfloor1/d\rfloor$ times. The resulting gaps, including the one back to the start, are at most $d$. Choose $N$ large enough to enter a requested interval on either side.

## Dido’s perimeter: the island, the rim, and the tick

**Challenges.** The isoperimetric equality selects the circular boundary. Every forward traversal of that circle encloses the same area and has the same length after one lap. The game supplies a clock by giving Eve one multiplication per tick. With equal tick durations and fixed total advance, the sum of squared advances is least when every tick buys the same distance. Interpreting that sum as travel energy assumes uniform motion *within* each tick. [Finite equality in Lean][energy] · [Geometric derivation][timed]

**Learning objective.** Use a circumference to reject an impossible acreage without claiming to know the island’s area. Then measure two directed advances on a hoop, accounting for a wrap, and explain what a witness at the first tick can distinguish that an end-of-walk tally cannot.

**Affordances.** [Bandle’s merchant, p. 980][bandle], gives Dido a reason to measure before we show her a formula: a claim above $L^2/(4\pi)$ is false; a smaller claim still needs evidence. Her co-area discussion on p. 983 suggests reversing the point of view: keep the watcher still and count passages. On a sixteen-notch hoop put $1,3/2,9/8$ at notches 0, 8, 2. Eve’s two moves buy eight spaces and ten. Move only the middle label to notch 9: now they buy nine and nine. Every notch reports the same total passages as before; the watcher at 9 reports a different answer at tick one. Nothing happened to the shape of the island.

## The non-logarithmic witness: what reaches the referee

**Challenges.** In §§3 and 10 Dido receives both readings of each checked move. In the refereed return game of §11.2 she can hear H after *two* moves while receiving only the opening and closing marks. The rules give the controller a private signal at each arrival. It credits contact through arrival and rearms from the held marker before the next move. At the closing halving it tells Dido whether every peg fired. The paper grants this observation for its game. Transferring the witness to the wider chase would require establishing those permissions there.

**Learning objective.** Run one check with just Alice’s two readings, the move’s halving bit, and the piece retained from her first move. For $x\to y$ compare $f(y)-f(x)+c$ with that piece. Explain why no logarithm, tick number, or cumulative count is needed. For a peg-based check, say exactly what extra observation turns a lower bound into an equality.

The restriction is a rule of play. We want to know whether the motion itself calibrates Alice’s ruler. Dido receives the marks Alice issued for a called move and may compare its directed length exactly with her retained piece. At the board the student can uncover the native label $3/2$ at notch 9 and use $3^{16}>2^{25}$ to show that $9/16$ is low. Uncovering the label and comparing its reading with an independently calibrated threshold changes the instrument.

There is a one-mark certificate with that stronger instrument. Suppose the referee may request any rational native label $x$ and compare $f(x)$ with a rational $K/N$, $N>0$. If $f(x_0)>\log_2 x_0$, choose a rational threshold strictly between the two. Just to the right of $x_0$ a rational $x$ still has $\log_2 x<K/N<f(x)$, by continuity of the logarithm and monotonicity of $f$. If the reading is low, choose $x$ on the left and reverse the inequalities. Comparing $x^N$ with $2^K$ certifies the logarithm’s side. This paper derivation gives one witnessing label per wrong scale. A search through all rational pairs of labels and thresholds will find one. In the move game each fixed wrong scale likewise fails at a finite move on a densely started schedule. A finite list of passing readings in either game still leaves room to bend the ruler between sampled marks.

**Affordances.** Run $9/8\to27/16\to81/64$ with the lower bend, the logarithm, and the upper bend. Dido has the same first piece $\rho$, endpoint marks, H tag, and exact total $2\rho$ in all three runs. Put one copy of the piece ahead of each actual departure. For $0<\rho<1$ a hit means the advance was at least $\rho$. The lower bend misses then hits, the logarithm hits twice, and the upper bend hits early then misses. Only the logarithm returns a true “all reached” bit. Its two lower bounds exhaust the total, so each payment was exact. Even the first hit alone would leave the logarithm and the upper bend indistinguishable. [Checked contact rule][peg] · [Three-way replay][silent]

## Recognition: how a comparison travels

**Challenges.** A passing check gives Dido an equality of differences, not point values on a dense set. Quoting continuity here both skips the proof and gives Alice a hypothesis she never granted. The argument must also distinguish one fixed scale that passes indefinitely from a new scale chosen to suit each announced horizon.

**Learning objective.** State the criterion for an irrational logarithmic stride. Among fixed nondecreasing scales $f:[1,2)\to[0,1]$ rooted by $f(1)=0$, the checks recognize the logarithm exactly when the checked moves **start** densely. On a blank hoop, prove unaided that dense starts suffice. Show what fixes the rate, why a displaced visited mark cannot survive, and what fixes an unvisited label.

Rehearse two moves of that proof in §3. Write $v=f(9/8)$ and $u=f(3/2)$. Put $v,u,1+v$ in weak order, explaining the comparison within a turn and the comparison across the seam. Then suppose that readings at visited labels have already been verified. Use $81/64<\sqrt2<3/2$ to trap $f(\sqrt2)$ between two known readings. Ask what happens as the visited neighbors close in. All positions on this walk are rational, so the student will never get to read $\sqrt2$ directly.

**Affordances.** Check the two unhalved moves $1\to3/2$ and $9/8\to27/16$. Equal payments imply

$$ f(9/8)-f(1)=f(27/16)-f(3/2). $$

The reader has carried the gap between two departures to the gap between two arrivals. Stage one of §10.2 **does take an average**. The question is what lets the verifier compare the mean payment per hop with $\theta=\log_2 m$. Averaging a list of passing checks alone just gives back the retained piece $\rho$.

Start at the root and choose any positive hop count $k$. On the lift, use dense checked starts just above each required departure to follow $k$ checked moves. Their payments and the intervening forward gaps give a final reading at least $k\rho$. Starting just below each time gives a reading at most $k\rho$. The verifier can make the *total* phase spent bridging gaps less than one turn on either chain, so both ends lie within one turn of $k\theta$. At an endpoint $x$ the lifted reading and the true phase count the same whole turns. Their within-turn readings $f(x)$ and $\log_2 x$ differ by at most one. Hence

$$ |k\rho-k\theta|\le 2,\qquad |\rho-\theta|\le 2/k. $$

The bound holds wherever the verifier stops, forcing $\rho=\theta$. Here $k$ counts checked hops assembled by order. Dido need never see $k$ consecutive checks or sample starts at any prescribed frequency. Knowing the rate still leaves the marks to prove. In stage two a near return would carry any displaced visited mark past a rooted whole turn in the wrong order. In stage three visited marks on either side squeeze the reading at every remaining point, even where Alice’s scale was allowed to jump. [Ordered hops, forced rate, and forced marks in Lean][dense]

## Wrong scales: a finite pass and a permanent blind spot

**Challenges.** Two distinct errors can cancel in a total. More subtly, an interval free of checked *starts* need not be free of checked *ends*: a bump placed there can spoil a move that starts outside it. The easy counterexample and the necessity direction of the recognition theorem need separate explanations.

**Learning objective.** Construct a wrong scale that passes two checks and another that passes every comparison between post-halving endpoints forever. Explain what a gap in the starting positions must hide for *all* single-move checks outside it to pass.

**Affordances.** The student owns the first rival already. Dido awards the notch-9 scale two passes, and the student can use the labeled board to prove the scale wrong. For the permanent rival, let Dido keep marks after **every** halving. All lie below $m$; Alice can leave the logarithm unchanged through $m$ and bend it above $m$. For the harder case write $f=\log_2+e$, keeping the correct first piece. A move sees $e(y)-e(x)$, not $e(x)$. The [gap construction][rival] moves copies of a small tent of error around the circle so that only the first and last contributions survive subtraction. It hides the *change* in error. [Post-halving counterexample][posthalf]

## Continued fractions: the head and the covered rectangle

**Challenges.** A finite string of digits may be a complete answer or the record made before somebody interrupted. The conventional terminal spelling of a rational number is harmless for naming the point but can destroy information about how to continue. A printed ellipsis does not tell a reader which operation is pending.

**Learning objective.** Extract counts by cutting off maximal squares, identify the remaining rectangle as a tail, and use that tail to recover the original ratio. Distinguish setting the tail to zero from having no information yet about its value.

**Affordances.** A $5\times2$ rectangle and a $5\times3$ rectangle leave the *same* $2\times1$ strip after counts $(2)$ and $(1,1)$ respectively. Cover both strips. At tail zero the records both say $1/2$; uncovered, the same tail $t=1/2$ gives $1/(2+t)=2/5$ and $1/(1+1/(1+t))=3/5$. The reader can point to the information that was discarded. Finishing and interrupting look identical on the page until the scrap is returned. [Head actions and their common continuation][heads]

## Minkowski’s question-mark function: what the bits are bits *of*

**Challenges.** Writing partial quotients in binary, expanding the original rational in base two, and evaluating a sequence of alternating binary states are different operations. At a dyadic output two spellings may name the same point. More important for a live source: no new switch *yet* does not mean no switch *ever*.

**Learning objective.** Decode a completed list of counts into state changes, read the resulting bits by binary place value, and say what remains undecided when only an initial run has arrived.

**Affordances.** Finish the two rectangles. Their lists are $(2,2)$ and $(1,1,2)$. Start in state zero immediately before binary place 1; switch before writing each place whose index is a cumulative count. With completion declared, keep the last state. Switches at 2 and 4 give $0.011000\ldots_2=3/8$; switches at 1, 2 and 4 give $0.100111\ldots_2=5/8$. Thus $?(2/5)=3/8$ and $?(3/5)=5/8$. At a mediant cut, such as $1/3$ between $0/1$ and $1/2$, this reading gives the two children equal binary intervals even though their ordinary lengths differ. The same scrap that distinguished the two ordinary fractions now asks one binary question: which result lies above half? [Change-of-state evaluation][changes]

## Carry observations: a tick, a new binary place, a completed digit

**Challenges.** An input address names a position, a carry reports one multiplication, and a refinement letter describes the stride. In §6.1 the mean of the first $n$ physical carry bits is $C_n/n$. The single unfinished turn gives $C_n/n\le\theta<(C_n+1)/n$. This is the first place to ask how much error survives division by the count. In §10.2 the count changes to checked hops and order supplies the bound. Whether Alice paid the right amount on an individual move still requires her readings.

**Learning objective.** Use a short physical transcript to enclose the stride, distinguish a forced carry from one that narrows the interval, and identify the event that closes an open continued-fraction digit.

**Affordances.** Five ticks of the $3/2$ walk produce `01010`. Tick 2 supplies the lower bound $1/2$, tick 3 the upper bound $2/3$. Tick 4 really does halve, but teaches the receiver no new direction. Tick 5 lowers the upper bound to $3/5$. The five reports record two halvings and give three refinement letters, `100`, the first three binary places of $?(\log_2(3/2))$. The last zero extends an open run. The next opposite letter will settle its length. Cover the multiplier and the reader can still do the receiver’s job. [Exact transcript and digit closures][cells]

## BIDDER: one near return, two verdicts

**Challenges.** “Which numbers would be prime if the odd numbers disappeared?” is an invitation to play; the mathematical objects we then name are *atoms*: numbers not expressible as a product of two positive even numbers. The decimal atom stream is not a carry tape. It specifies a rate from which we make a carry tape. The very large deadline is not a simulation length or the time needed to find the decimal digits.

**Learning objective.** Find the first atoms and index them. For one proposed rate $r$, distinguish an observer waiting for a wrong predicted halving from one waiting for $kr-C_k$ to leave $[0,1]$, where $C_k$ counts actual halvings through tick $k$. Explain why the first observer can stop while the second must continue.

**Affordances.** $36=2\cdot18=6\cdot6$ loses unique factorization into atoms, yet the atom at index $j$ is still $4j+2$, starting at $j=0$. Random access here means being able to ask for a specified atom directly, not sampling one at random. Concatenate the atoms: $\theta=0.261014182226\ldots$. For the candidate $12791/49005$, the first wrong carry comes at **49,005**: the candidate completes a turn just before Eve does. The residual is exactly 1, still allowed by the second observer. A 39-digit next partial quotient puts the first *strict* failure at $q_9+q_{10}\approx 2.20\times10^{43}$ ticks, where $q_9$ and $q_{10}$ are the denominators of the ninth and tenth convergents. A hundred decimal digits suffice to recover the needed convergents by bounding the unseen suffix. [BIDDER’s atoms][atoms] and [recorded spike][spike] supply the example; [the exact comparison][biddercheck] applies the [Lean exposure theorem][exposure] to it.

## Finite evidence: a point, a promise, or an error bound

**Challenges.** “The digit is correct” needs a subject. It may refer to the named point or to every point still allowed by the prefix. Likewise, a finite error bound in §11.3 refers to one committed scale. It depends on how well successful move starts cover the circle and how accurately their advances were checked. A long list of successes can leave a whole interval untested.

**Learning objective.** Give a true point answer and decline an unwarranted continuation promise on the same input. Distinguish refuting a figure, bounding an error at stated precision, and identifying a scale from an infinite family of checks.

**Affordances.** The address `011` names $11/8$. Its first fractional logarithmic bit is `0`: $(11/8)^2<2$. But its possible continuations fill $[11/8,3/2)$, which straddles $\sqrt2$, so the answer for *all* continuations is `?`. Append two zeros. The point has not moved, yet its smaller interval $[11/8,45/32)$ lies entirely below $\sqrt2$. The reader gains a promise without gaining a different point. On the separate, rooted $3/2$ walk, $7/12$ predicts 52 halving bits correctly; tick 53 refutes it. A finite failure is decisive in a way that any finite string of passes is not. [Point and promise][retained] · [The 53rd move][tick53]

The same $7/12$ that failed as an exact stride is useful in §11.3 as a convergent. For a convergent $p/q$ of $\theta$, the points $jp/q\bmod 1$ for $0\le j<q$ form an exact grid. Moving them to $j\theta\bmod 1$ shifts them in one direction by amounts spanning $(q-1)|\theta-p/q|<1/q$. The largest new gap is less than $2/q$. Thus $7/12$ bounds the gaps between the first twelve orbit positions by $1/6$ of a turn. The verifier combines such a bound with the coverage and tolerance of the actual checks to bound the error of the whole reading. The caller can keep flipping its toggle without knowing $q$. [Finite-tolerance derivation for §11.3][finite-returns]

## Whose clock runs through a handoff?

**Challenges.** A count from the root and a count since joining can refer to the same closing halving and support different verdicts. Which opening did the receiver witness, and what survived from it? Alice commits a scale and, in Appendix C, appends blocks of calls and silences. The paper times Eve’s moves and counts witnessed reports. A rooted tick number available to the verifier can still be unknown to Dido.

**Learning objective.** For a proposed deadline, name the starting event, who witnessed it, and what information survives the handoff. Distinguish a test of a constant rate against a running count from Dido’s single-move comparison of a committed scale, which needs no running count.

**Affordances.** Keep the $3/2$ walk and the figure $7/12$ fixed. A count from the root exposes the figure on tick 53 when $53(7/12)-31=-1/12$. Now report only the length and total halvings of a stretch of at most twelve moves. However late it begins, the observer can choose a starting mark in the closed turn that puts the $7/12$ prediction inside the final closed turn. Each endpoint comparison gets its own choice of starting mark. [Restarted-count calculation][restart]

## Handoffs: a best estimate that also remembers

**Challenges.** Whether a record is good depends on the question and the loss. The best number for worst-case absolute error need not survive the next pass-or-fail test longest. A reduced fraction can be sent exactly, but its numerator and denominator can grow. Across checks in §§10–11, Alice’s scale $f$ stays installed and Dido keeps the actual first piece $\rho$. Exact copying and comparison of the piece are resources the game grants. The one-bit toggle counts the caller’s memory. The controller’s bit reports whether every peg fired. The game assigns no bit price to the ruler or the piece.

**Learning objective.** Tell whether a proposed report supports the next operation. Prove sufficiency by recovering what the receiver needs, or insufficiency by exhibiting two histories with the same report and different required answers.

**Affordances.** After twelve ticks of the $3/2$ walk the carry-compatible rates fill $[7/12,3/5)$. Hand over just their midpoint, in lowest terms: $71/120$. Subtract and add one to its numerator and reduce: the receiver gets both endpoints back. Given the tick and subsequent carries, she can resume. The [midpoint recovery theorem][midpoint] uses the arithmetic of these particular neighboring fractions. Now hand over the rectangles’ common terminal value $1/2$ instead. Even with their common digit sum, it does not say which way the next digit moves the result. One exact number remembers; another forgets. The next question tells us which is which.

What would it cost to take the ruler away? Fix $1<m<2$. Joining $(1,0),(m,r),(2,1)$ by straight segments gives an admissible scale with first piece $r$ for every $0<r<1$. Even with $r$ fixed, choose another label $m<u<2$ and vary its height between $r$ and 1. This gives uncountably many scales with that same piece. There are only countably many finite bit strings. A fresh receiver given bits alone therefore cannot recover an arbitrary piece or scale exactly from a finite message. A particular scale may have a short formula. To price a particular *verdict*, specify what the receiver can still observe and which later question the message must answer.

## Circuit complexity: who gets to ask after the message is gone?

**Challenges.** A one-way handoff, a finite-state machine running from its state alone, and a circuit that can reread all its inputs give the receiver different resources. The public digit sum $S$ specifies the family of heads whose messages must be distinguishable. A receiver indexed by physical tick would first have to establish which histories can reach that tick.

**Learning objective.** Demonstrate a necessary bit with two histories and one common late question. State the [sharp $S-1$ bit bound][circuit] with its access rule: every framed head is allowed, the receiver gets one fixed-length deterministic message as its only information about the head, and the requested continuation and output bit may be chosen later. Identify the change of rules that makes the counting argument inapplicable.

**Affordances.** The two rectangles are already the smallest nontrivial communication problem: same old value, same appended digit 2, opposite answers to “above half?” More generally, $S$ counters in a row admit $S-1$ possible cut locations. A cut mask is a history. For distinct masks there is a legal bit query separating them, so a message must distinguish all $2^{S-1}$ masks; copying the mask attains the bound. With digit 2 fixed, letting Dido announce a [menu of prefix lengths][menu] before the handoff changes the price to one bit per menu entry. The student can change the price of information just by moving a question earlier.

## Banach–Mazur: choosing checks against another player

**Challenges.** A recognizing schedule is an infinite object. A strategy tells Eve what finite move to make after anything Alice can legally do. On the $3/2$ walk Eve can flip one bit at each heard halving. Lean proves that the *called* returns open densely in $[1,3/2)$ and that Alice’s fixed rooted nondecreasing scale is logarithmic if every call *settles*. To settle a call, Dido needs an exact total from the halving marks and one bit confirming that every peg fired. On H the controller must rearm from the held mark at the silent arrival. [Density of the calls][called] · [Recognition if every call settles][settled]

**Learning objective.** Play several turns by appending nonempty finite strings of calls and silences. Explain why a player can force a check in each of a countable list of intervals, and name the observation that player used. Distinguish a winning rule in this schedule game from one executable at witnessed halvings alone.

**Affordances.** Give Alice the chalk long enough to append any finite block. Hand Eve one interval on a slip of paper: her task is to get a call to start there, not to undo Alice’s block. A single successful call survives every future extension; no finite prefix prevents a later visit. Only after playing do we need the names *open* and *dense* in the space of schedules. [Telgársky, p. 241][telgarsky], identifies the two-block version with Banach–Mazur play. Replace the interval slips with a toggle flipped at each witnessed halving: [every other return][alternate] gives Eve a rule she can follow without seeing the coordinate. The two versions make her access to information something the reader can vary.

## BS(1,2): which arithmetic survives the trip to the circle?

**Challenges.** A group presentation is an expensive way to introduce two easy operations. Worse, writing “add one on the log-circle” can give a name to a move that is not well-defined there. The mixed-arithmetic line walk is a comparison, not the dynamics assumed by recognition.

**Learning objective.** Derive $DT=T^2D$ on the line for $T(x)=x+1$, $D(x)=2x$, with the rightmost operation first. Test whether each operation still makes sense when numbers differing by a power of two are identified.

**Affordances.** “Add one, then double” and “double, then add two” both put the chalk at $2x+2$. Now cover everything except the base-two circle position. The representatives 1 and 2 coincide. Adding one would send them to 2 and 3, which occupy different marks. Which representative on the line did the player hold? In the decimal-walker experiment from Hyland’s *Note on the Frequency of Leading Digits*, the active addition step restores the line value from exponent, logarithmic mantissa, and sign before acting. [The walk in the manuscript][benford] · [Addition in the simulation][benford-addition]

## Bowen’s question: who authorized that average?

**Challenges.** An accurate report from every tile leaves open how to weight the reports and where to stop counting. Bowen gives §9 a question to carry into §10.2. What makes a count safe to stop at any length? For the verifier’s chains the answer comes from order and a uniform bound on the endpoint error. No choice of an invariant probability measure over checked starts enters that argument. [The old manuscript’s demon][demon]

**Learning objective.** Stop both counts. How much of the tree lies in its last generation? After $k$ checked hops, how far could the mean payment lie from $\theta$? Then name what the forced rate still leaves to prove about individual marks.

**Affordances.** Color the root and even generations of a binary tree black, odd generations white. At depth $h$ the last generation contributes $2^h$ of the $2^{h+1}-1$ vertices counted, about half the tally however deep one goes. The black fractions along even and odd depths tend to $2/3$ and $1/3$. Beside them write the possible error $2/k$ in the mean payment per hop. Here stopping farther out forces the two rates together. Bowen’s §2.1, equation (2.5), integrates local densities against a measure. His §2.3.1 gives an obstruction to an invariant probability under the full orientation-preserving isometry group for the binary tiling space in question. The colored tree is our board example. [Bowen, *Density in Hyperbolic Spaces*][bowen]

## What comes back from the descent?

**Challenges.** A reader going straight from Part II to §10 has the lift, near returns, and order needed for exact recognition. What the descent adds is a way to ask whether someone holding a particular record could act on the theorem. In §11.3 its convergents bound a finite error. In §§11–12 its handoff test applies twice. Cover the history, give a second reader the surviving record, and ask the same question of every history that could have produced it.

**Learning objective.** Use the rectangle heads from §5 to teach that test. Evaluating either interrupted head at tail zero gives $1/2$. Resume the two heads with the same digit 2 and their completed question-mark readings are $3/8$ and $5/8$. Now ask “did both moves pay exactly?” of the identical H records from the logarithm and the upper bend. The extra controller bit earns its place by separating those two answers.

**Affordances.** In §12 the multiplier $3/2$ is public. Dido hears G or H after joining at an unknown $x$. One multiplication and one halving give a factor $3/4$ on G. Two multiplications and one halving give $9/8$ on H. She receives no Alice marks here. She can bound the log of a *known ratio* $r$ between bookmarks by comparing $r^N$ with $2^K$ for successive thresholds $K/N$. Her question concerns the Day errors of those two occurrences.

Rooted arrivals 11 and 42 give the same G–H–H record and opposite winners. Even the exact logarithmic span agrees. Here the full record so far warrants “undecided.” To resume, pass on the two occurrence names and six rationals. For the unknown opening $x$ these are the current factor $a$, the bounds $[L,U)$ on $x$, the factor $b$ frozen at the second bookmark, and the two bounds on the log span. On the worked run the next H multiplies $a$ by $9/8$. Using $1\le ax<3/2$ brings the native span below $52/729$, which is below the *saved* log lower bound $19/256$. The receiver can now name the first bookmark. [Worked handoff and opposite winners][bookmarks]

## Fast reciprocal square root: erase the constant

**Challenges.** Keep Kahan’s *square-root* construction distinct from the *reciprocal-square-root* code. Do not say the bit pattern contains an exact logarithm, that Newton supplies the first guess, or that recognizing the logarithm determines a hexadecimal constant. The encoding, its exponent bias, the tuning criterion, and the refinement step have different jobs. [Coonen, especially pp. 2–5][coonen], supplies the history and bit-level reading; [Day][day] analyzes the coarse approximation and its refinement.

**Learning objective.** With the constant covered, reconstruct why `constant - (i >> 1)` can seed a reciprocal square root for a positive normal binary float. Explain what survives forgetting the constant, and which details require knowing the representation and how the result will be scored.

**Affordances.** The scale Dido rejected is exactly the scale the fraction field supplies. Write $x=2^k u$ with $1\le u<2$. The coarse reading $k+(u-1)$ agrees with the logarithm at powers of two and advances by exactly one on doubling. In true log coordinates, reciprocal square root negates and halves the reading. Reinterpret the bits as an integer and the right shift performs the coarse halving; subtraction reverses its sign. Even the untuned offset is reconstructible. Let $B$ be the integer encoding of $1.0$, and $I$ the input bit pattern read as an integer. Subtract the bias, negate and halve, then restore the bias: $B-(I-B)/2=3B/2-I/2$. Erasing the hex literal has left us the shape of the instruction and a starting value for the constant, but not its tuned low bits. A student who first met Kahan’s trick as “three bits by magic” can now say why there was a useful first guess to refine.

[repo]: https://github.com/Protonk/landfall/tree/36b13e753373fa3e449b5026ec38e2ab0fd75eac
[circle]: https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/BNHA/SirNighteye/DONT-BELIEVE-ME-JUST-WATCH.md#the-coordinative-consequence
[walk]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryClock.lean
[energy]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryClock.lean#L139-L168
[timed]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/CARRY-CLOCK.md#the-timed-form-of-didos-equality
[bandle]: https://doi.org/10.1090/noti1576
[peg]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/MovePassage.lean#L39-L123
[silent]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/PASSAGE-AT-A-SILENT-MOVE.md
[dense]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/DenseChecks.lean
[rival]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/DenseChecks.lean#L437-L575
[posthalf]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/DenseChecks.lean#L666-L749
[heads]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/CHANGE-EVALUATION.md#which-pieces-compose
[changes]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/ChangeEvaluation.lean
[cells]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/CARRY-CELLS.md#the-walk-by-three-halves
[atoms]: https://github.com/Protonk/BIDDER/blob/cb4cf7de0bc6dc77df219a09ed7dd1b357187aac/README.md#what-this-is
[spike]: https://github.com/Protonk/BIDDER/blob/cb4cf7de0bc6dc77df219a09ed7dd1b357187aac/experiments/acm/cf/cf_spikes.csv#L2
[biddercheck]: https://github.com/Protonk/landfall/blob/02259ee25f3fe46644204f2968956c276a2243a9/OPEN-QUESTIONS.md#two-verdicts-on-a-bidder-convergent
[exposure]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryRateDigits.lean#L149
[alternate]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/ALTERNATE-RETURNS.md
[finite-returns]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/ALTERNATE-RETURNS.md#what-finitely-many-successful-returns-certify
[bookmarks]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/DAY-ERROR-COMPARISON.md#a-fourth-report-decides-an-earlier-pair
[retained]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/RETAINED-MARKS.md#the-digit-at-011
[tick53]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryClock.lean#L425
[restart]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/UNBROKEN-COUNT.md#a-count-that-restarts-leaves-an-interval-of-figures-for-ever
[midpoint]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CarryCellMidpoint.lean
[circuit]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/CircuitInterface.lean#L184
[menu]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/ContinuationMenu.lean#L51
[called]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/HalvingVisits.lean#L44
[settled]: https://github.com/Protonk/landfall/blob/36b13e753373fa3e449b5026ec38e2ab0fd75eac/formal/Arithmetic/DenseReturns.lean#L63
[telgarsky]: https://doi.org/10.1216/RMJ-1987-17-2-227
[benford]: https://github.com/Protonk/benford/blob/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94/memos/note/NOTE-ORIG.md#L76-L82
[benford-addition]: https://github.com/Protonk/benford/blob/d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94/sim/_lib/walkers/bs1k.py#L174-L179
[demon]: https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md#L142-L160
[bowen]: https://hdl.handle.net/2152/10916
[coonen]: https://0x5f37642f.com/documents/CoonenFunParts.pdf
[day]: https://arxiv.org/abs/2307.15600
