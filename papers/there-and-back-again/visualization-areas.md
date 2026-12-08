# There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle — visualization inventory

[Conceptual areas](conceptual-areas.md) · [Working outline](there-and-back-again-outline.md)

## The circle and the scale: where is halfway?

**Challenges.** A circle supplies apparent distances before its labels have earned them. Placing either $\sqrt2$ or $3/2$ opposite the seam silently chooses a reading; treating one placement as visually correct and the other as distorted prejudges the question. A transformation between scales can also look like motion of the underlying numbers rather than a change in their placement. The seam, the direction of travel, and the meaning of equal arcs need independent visual identities.

**Learning objective.** Read the same hoop under equal-difference and equal-ratio placements. Identify what remains fixed, what changes, and which operation each placement makes uniform. Distinguish passing the seam from arriving at it.

**Affordances.** The unchanged rim provides a stable object against which different placements become legible. Retaining the reader’s first halfway mark makes subsequent disagreement inspectable rather than merely announced. The two moves by $3/2$ supply distinct visual events—departure, passage through home, and arrival at $9/8$—that give the proposed halfway mark something to answer for.

## Eve’s walk: an irrational multiplier can come home

**Challenges.** Uniform angular motion on a logarithmically labeled circle can make logarithmic evaluation appear to be part of Eve’s procedure. Conversely, equal screen distances on an affine scale can imply equal multiplicative advances. A dense-looking scatter does not establish density, and two marks occupying the same pixels do not establish an exact return. The multiplier’s rationality and the stride’s rationality must remain distinct.

**Learning objective.** Put arrivals 12, 41, and 53 of the $3/2$ walk on a hoop with the seam visible from both sides. Unroll it and put each just before or after its nearest whole turn. Use the small gap between two visits in one cell to show how a later walk can reach any shaded interval. A reader should be able to repeat the construction for a narrower interval.

**Affordances.** The $\sqrt2$ and $3/2$ walks provide a controlled contrast using the same starting point and normalization rule. Exact position labels can remain attached to the successive marks, while halving events have their own record. The return equation $m^q=2^p$ connects the visual encounter to the arithmetic that decides it.

## Dido’s perimeter: the island, the rim, and the tick

**Challenges.** A circular boundary can suggest that Dido has determined both shape and speed. Equal-looking movements can import uniform motion within a tick, although that interpretation is a geometric derivation distinct from the checked finite energy equality. Overlapping traversals conceal multiplicity; straight chords can be mistaken for traveled arcs. A perimeter bound can also be presented as though it measured the enclosed area. The collective requirement on all advances is harder to convey than the appearance of any one advance.

**Learning objective.** Separate enclosure, boundary length, directed travel, and timed arrival. Read both total passages and passages completed by a particular tick, and explain how two traversals of the same circle can agree on the former and disagree on the latter.

**Affordances.** The sixteen-notch example holds the island and rim fixed while changing only the middle label. Eight-plus-ten and nine-plus-nine preserve the total advance but redistribute it between ticks. Stationary watchers make the distribution of passages accessible, while the common total exposes the dependence of each local allocation on the others.

## The non-logarithmic witness: what reaches the referee

**Challenges.** The refereed game in §11.2 gives the controller a private arrival signal and a held marker. Showing its view to Dido would answer the question before she receives the report. Keep contact, arrival, rearming, and publication of the bit visibly distinct. The equality of the endpoint total is supplied by the marks. A pair of coincident pixels could never certify it.

**Learning objective.** Reconstruct a check from the two supplied readings, the move’s halving bit, and the retained first piece. Identify the evidence furnished by contact and the additional evidence needed to establish equality of advances.

On the sixteen-notch board, cover the native labels while Dido compares pieces. Uncover $3/2$ at notch 9 only after the student has awarded the two passes. Write $3^{16}>2^{25}$ on the student’s side of the board. Both verdicts can stay visible once the reader can point to who had the label and who had only the marks.

**Affordances.** Give a reader playing Dido three identical cards for the H return from $9/8$ to $81/64$. Each shows the original piece, the same two endpoint marks, and H. Each total is exactly $2\rho$. On the controller’s side, run the lower bend, logarithm, and upper bend past the silent arrival at $27/16$. Mark their two hits or misses in order. The upper bend strikes early, so show the distance from that strike to the held arrival where the next peg is armed. At the closing halving turn over each card to reveal just the “all reached” bit, respectively 0, 1, and 0. Dido can now identify the run with two exact payments. [Three readings and the private closure](../../PASSAGE-AT-A-SILENT-MOVE.md)

## Recognition: how a comparison travels

**Challenges.** Connecting observed marks with a smooth curve can supply continuity rather than explain how the proof avoids assuming it. A cloud of successful checks can suggest that point values are already known, although the checks initially establish only equal differences. Checked departures and checked arrivals must remain distinguishable. A visual sequence that quietly redraws the scale at each horizon can substitute a succession of finite successes for one fixed scale passing indefinitely.

**Learning objective.** In §3 put $f(9/8)$, $f(3/2)$, and $1+f(9/8)$ on an unrolled hoop. Ask the reader to justify their order even if Alice has given two labels the same mark. Leave $\sqrt2$ blank, bracket it with verified visits on either side, and let the reader bring the brackets in. At the exit give back the blank hoop and let the reader supply the entire forcing argument.

**Affordances.** Put the two unhalved moves $1\to3/2$ and $9/8\to27/16$ on the board. Bracket the gap between departures, then the equal gap between arrivals. For stage one give the verifier two lines unrolled from the root. On the upper line choose each next checked start just above the preceding arrival, on the lower line just below. Label $k$ as the number of checked hops used. At $k\theta$ mark one turn for the *total* slack on either chain and one more for the lifted endpoint reading. Order traps $k\rho$ in that band. Divide its half-width by $k$ to show the uncertainty $2/k$ in the mean. Keep the individual marks on the board once the rate is fixed. A near return tests a displaced mark against the root, and two known marks can squeeze an unvisited one. [Ordered hops and rate proof](../../formal/Arithmetic/Recognition/OrderedHops.lean#L121)

## Wrong scales: a finite pass and a permanent blind spot

**Challenges.** A plot of the scale error alone can obscure the quantity a move actually tests: the difference between its endpoint errors. An apparently unobserved region may contain checked arrivals even when it contains no checked departures. A single localized bump therefore does not illustrate the general blind-spot construction. Finite success, permanent agreement on a restricted set of endpoints, and cancellation along transported error copies are different mechanisms. A rival’s visible deformation must also respect the hypotheses under which it is admitted.

**Learning objective.** Locate the error at both ends of a checked move and determine what survives subtraction. Distinguish a finite pass from a permanent restriction on what the observer can detect.

**Affordances.** The moved middle notch gives finite agreement. For the lower bend on the rooted $3/2$ walk, pin the endpoint readings at $9/8$ and $81/64$ and lower the middle reading at $27/16$ by $d=\log_2(72/67)$. Against the original piece $\rho=\log_2(3/2)$, the two advances are $\rho-d$ and $\rho+d$. Cover the middle and the same $2\rho$ total survives. This bend agrees with the logarithm at every post-halving mark. In the general gap construction, follow the translated tents through subtraction to see which moves change. [Checked cancellation](../../formal/Arithmetic/ConsecutiveCopies.lean#L167) · [Rival for a missed interval of starts](../../formal/Arithmetic/Recognition/DenseStarts.lean#L234)

## Continued fractions: the head and the covered rectangle

**Challenges.** A completed dissection and an interrupted dissection can leave indistinguishable printed digit lists. Covering a tail can look like removing it, and removing it can look like setting it to zero. Rescaling or rotating the remaining rectangle can erase its relationship to the earlier cuts. A conventional terminal spelling preserves a rational point while potentially losing the action on a continuation. Decorative self-similarity does not by itself communicate which operation remains pending.

**Learning objective.** Read partial quotients as counts of maximal squares, identify the remaining rectangle and its role, and recover the original ratio from the head and tail. Distinguish unknown continuation from declared completion.

**Affordances.** The two rectangle histories already provide the same remaining strip with different surrounding records. Covering and uncovering changes access to that strip while preserving its identity. Their common terminal value $1/2$ and different responses $2/5$ and $3/5$ to the same tail make the lost continuation information concrete.

## Minkowski’s question-mark function: what the bits are bits *of*

**Challenges.** A row of binary symbols can be mistaken for the binary expansion of the partial quotients or of the original number. Equal-width cells can ambiguously represent binary positions, elapsed time, or equal numerical intervals. A trailing run may look settled merely because the display ends. Dyadic aliases can appear to be distinct values, while equal binary interval lengths can be mistaken for equal ordinary fraction lengths.

**Learning objective.** Trace counts into cumulative switch positions, switches into alternating states, and states into binary place values. Identify which part of the output is settled and what remains open in a live record.

**Affordances.** The completed rectangle examples preserve continuity with the preceding area while producing $3/8$ and $5/8$. The initial state, the switch-before-writing convention, and the completion signal each have a distinct job that can be made perceptible. Corresponding ordinary and binary intervals expose how a mediant cut divides equal question-mark arcs despite unequal ordinary lengths.

## Carry observations: a tick, a new binary place, a completed digit

**Challenges.** A shared horizontal axis can make physical ticks, refinement letters, and completed digits look interchangeable. Keep a place for each tick, including a forced carry that leaves the known interval for the stride unchanged. At tick $n$ put the mean of the carry bits, $C_n/n$, at the left edge of $[C_n/n,(C_n+1)/n)$. Label the width $1/n$. The reader now has a count to compare with the $k$ checked hops of §10.2.

**Learning objective.** At each physical tick, identify what happened, what was learned, and whether an open continued-fraction digit closed. Read the three records as related accounts with different subjects and event times.

**Affordances.** The five-bit transcript `01010` supplies a particularly economical distinction: tick four contains an actual halving but no new refinement, while tick five extends an unresolved run. The carry record, the changing interval of possible strides, and the refinement word can retain their separate identities. Covering the multiplier leaves a complete demonstration of what the receiver earns from the transcript alone.

## BIDDER: one near return, two verdicts

**Challenges.** The atom stream, the rate it defines, and the carry tape generated from that rate are different objects. A visual shortcut between them can conceal an entire change of interpretation. “Random access” can suggest random sampling. Compressing the enormous deadline onto a short axis can obscure its magnitude; an extended animation can instead imply that the deadline was found by simulating every tick. Contact with residual boundary $1$ must not look like a strict exit from the permitted interval.

**Learning objective.** Follow the passage from indexed atoms to a specified rate, then distinguish the two observers’ stopping conditions. Explain why a wrong predicted halving can already be known while the closed residual test still passes.

**Affordances.** The same candidate, $12791/49005$, serves both observers. The event at tick $49{,}005$ gives a common anchor: one verdict changes while the other does not. The later strict-failure deadline near $2.20\times10^{43}$, together with the hundred-digit certificate, separates observation time from the finite arithmetic used to establish it.

## Finite evidence: a point, a promise, or an error bound

**Challenges.** A sharp point marker and a shaded interval can accidentally suggest an estimate and a probability distribution rather than a named point and a set of allowed continuations. Visual overlap with a threshold does not decide exact containment. A narrowing interval can suggest that the point itself is moving. Many passing marks can look like recognition of a scale, and a smooth limiting trace can hide the distinction between exact recognition and a finite error guarantee.

**Learning objective.** Identify the subject of each displayed answer: the named point, every allowed continuation, or a committed scale. Distinguish a decisive refutation from a finite promise at stated precision.

**Affordances.** Keep the point at $11/8$ and draw a line at $\sqrt2$. The interval $[11/8,3/2)$ for `011` straddles that line. Appending two zeros brings the upper edge down to $45/32<\sqrt2$. The first logarithmic bit is now `0` for every continuation. In the separate $7/12$ trial, tick 53 gives a finite refutation after 52 passing ticks. [Point and continuation calculation](../../RETAINED-MARKS.md#the-digit-at-011)

For §11.3 put the rejected $7/12$ back on the board. Mark the twelve grid points $7j/12$ on a circle and shift each to $j\theta$ modulo one. The largest new gap is less than $2/12$ of a turn. Show the actual successful starts on a second copy of the circle so the reader can distinguish the verifier’s landmarks from the coverage the checks earned. Both enter the finite error estimate. [Finite-tolerance argument](../../ALTERNATE-RETURNS.md#what-finitely-many-successful-returns-certify)

## Whose clock runs through a handoff?

**Challenges.** Show where a receiver joined the walk. A timeline with the rooted tick number still visible can silently give that number to someone who has heard only a window of reports. In §11 separate a call at the opening from its verdict at closure. In §12 put the rooted indices on the verifier’s replay and give Dido only the tags since her opening.

**Learning objective.** Identify each clock’s starting event, witness, and surviving record. Read the difference between a rooted count and a fresh local count, and distinguish both from the single-move comparison that needs no running count.

**Affordances.** Keep the $3/2$ walk and the proposed rate $7/12$ fixed. At rooted tick 53, show $53(7/12)-31=-1/12$. For a restarted stretch of at most twelve moves, give the receiver its length and total halvings. Let the reader choose a fresh starting mark in the closed turn that fits that endpoint comparison. Each stretch gets its own choice. [Restarted-window theorem](../../formal/Arithmetic/FreshWindows.lean#L30)

## Handoffs: a best estimate that also remembers

**Challenges.** Carry the same handoff exercise from §§5 and 8 into §§11 and 12. Cover the old history, give a second reader exactly what survives, then reveal the question or the next public report. Keep the same underlying scale in §11 and the same two bookmarked occurrences in §12. Equal-sized cards can conceal how many bits a fraction takes to write or whether a measured piece is still within reach.

**Learning objective.** Determine what can be reconstructed from the actual packet and use that reconstruction to continue. Recognize an insufficient packet through two compatible histories that demand different answers to the same later question.

**Affordances.** Give the receiver $71/120$ in lowest terms. Subtracting and adding one to the numerator recovers $7/12$ and $3/5$ after reduction. Now hand over the two rectangle heads’ common terminal value $1/2$ and announce digit 2. The two results are $3/8$ and $5/8$. How could the receiver answer “above half?” Reuse the exercise at the H return. Hand over the endpoint cards from the upper bend and the logarithm and ask “did both moves pay exactly?” Anyone who must answer yes or no from the card alone will give the same answer twice.

## Circuit complexity: who gets to ask after the message is gone?

**Challenges.** Draw what stays within reach after the handoff. For §8’s $S-1$ bound the receiver gets a bit string and the old head is covered. Put the later question beside the pair of heads it separates. Different pairs may need different questions. In §11 Alice’s installed ruler stays on the table and Dido keeps the measured piece she can copy. Label the caller’s toggle and the controller’s outgoing bit separately. Drawing the whole ruler or the length $\rho$ inside a one-bit box would give a false price for the game.

**Learning objective.** Locate the communication boundary, identify what remains accessible after it, and explain why a late query forces a message to distinguish histories. State which change in access or query timing changes the information requirement.

**Affordances.** The $S-1$ gaps between $S$ counters make the finite family of cut masks directly inspectable. The two rectangle histories supply a minimal collision with a common late query. Moving the announcement of a prefix-length menu before the handoff changes which distinctions the message must preserve, making the timing of a question a visible resource.

## Banach–Mazur: choosing checks against another player

**Challenges.** One illustrated play shows one sequence of replies. A spatial display of target intervals can also grant Eve coordinates she cannot observe. On the $3/2$ walk Eve can call every other return by flipping a bit at each heard halving. Lean proves that these calls open densely in $[1,3/2)$ and that Alice’s fixed rooted nondecreasing scale is logarithmic if every call settles. Mark the call when it opens. Mark settlement only at closure, when the endpoint total is exact and the controller reports that every peg fired. [Density of called openings](../../formal/Arithmetic/HalvingVisits.lean#L44) · [Recognition from settled calls](../../formal/Arithmetic/DenseReturns.lean#L63)

**Learning objective.** Read alternating finite extensions as legal moves, identify the observations used to choose a reply, and explain how a successful call persists through later extensions. Distinguish a schedule strategy from an executable rule based on witnessed halvings.

**Affordances.** Appending finite blocks supplies visible commitment: earlier choices remain part of every continuation. Target intervals give each reply a specific task, and the persistence of an achieved call makes the relevant notion of openness tangible. The every-other-return toggle supplies a contrasting rule whose state changes at witnessed events. Requests and supplied readings can retain distinct event identities.

## BS(1,2): which arithmetic survives the trip to the circle?

**Challenges.** Drawing an arrow on a circle can make an operation look well-defined there before representative independence has been checked. A group diagram can obscure the elementary actions it names. The choice of base also matters: the base-two quotient in the teaching example and the decimal mantissa circle in the earlier experiment are not interchangeable displays. An attractive mixed-walker visualization must not quietly become the dynamics or a premise of recognition.

**Learning objective.** Follow the two operation sequences yielding $DT=T^2D$ on the line, then determine what their projected circle positions retain. Identify the datum needed when addition distinguishes representatives that the quotient identifies.

**Affordances.** The two routes to $2x+2$ preserve the distinction between operation order and final value. The representatives $1$ and $2$ provide a minimal test of the quotient: they coincide before addition and separate afterward. Selectively exposing exponent, mantissa, and sign connects the missing information to the full-state reconstruction used by the earlier walker.

## Bowen’s question: who authorized that average?

**Challenges.** Equal screen areas, equal tile symbols, and equal numbers of samples can each impose a different weighting. Compression toward a hyperbolic boundary makes visible density especially liable to be mistaken for mathematical density. Put a stopping frontier on the colored tree and a stopping point on the verifier’s ordered chain. Both displays take an average. The pictures have to show what gives the last generation so much weight and what keeps the chain’s endpoint error bounded.

**Learning objective.** Identify the numerator, denominator, and stopping error in each picture. Explain why choosing even or odd depths changes the limiting black fraction and why choosing any growing sequence of hop counts forces the same rate.

**Affordances.** Shade the newest generation and write its share $2^h/(2^{h+1}-1)$ beside the running black fraction. It still occupies about half the display when the even and odd fractions approach $2/3$ and $1/3$. Alongside it let the reader stop the ordered chains at $k$ or $2k$ checked hops. The endpoint allowance stays at two turns. On the per-hop scale it shrinks from $2/k$ to $1/k$. Keep this board comparison separate from Bowen’s binary tiling space.

## Later news about an earlier Day error

**Challenges.** Put the public rule $m=3/2$ beside Dido’s G/H reports and leave the native opening $x$ covered. Let her calculate the ratio between her named bookmarks from the tags and bound its logarithm by comparing rational powers. Alice issues no marks in this exercise. Keep the two bookmarks fixed when the fourth tag arrives. Rooted arrivals 11 and 42 yield identical G–H–H handoffs with opposite winners. Put those indices in the verifier’s replay.

**Learning objective.** Hand a fresh reader the occurrence names, the running factor and opening bounds, the frozen second factor, and the saved log bounds. Give them the fourth tag and ask them to name the winning bookmark. Have them point to the bound they updated and the bound they inherited.

**Affordances.** Open §12 at the G–H–H handoff. Write $x$ for the unknown first position and $bx$ for the second, with $b=243/256$ frozen. On aligned rulers, draw the native span’s interval $[13/192,39/512)$ and Dido’s enclosure $[19/256,5/64)$ of the fixed log span. They overlap. On the next H, lower the upper edge of the native interval to $52/729$. Now $x-bx<52/729<19/256\le\log_2(256/243)$, so the first bookmark wins using the saved log bound. [Worked handoff](../../DAY-ERROR-COMPARISON.md#a-fourth-report-decides-an-earlier-pair) · [Verdict with the saved bound](../../formal/Arithmetic/BookmarkTrace.lean#L66)

## Fast reciprocal square root: erase the constant

**Challenges.** A continuous logarithmic ruler can make the integer encoding look like an exact logarithm and a right shift look like exact real division. A single transformation can conflate exponent bias, coarse approximation, constant tuning, and Newton refinement. The square-root construction and reciprocal-square-root code need distinct identities. The scope of positive normal binary floats matters. Recognition of the logarithm does not determine the tuned hexadecimal constant, and visual convergence of a refinement does not explain where its first guess came from.

**Learning objective.** Follow a positive normal float through its numerical value, integer encoding, coarse reading, and transformed first guess. Reconstruct the roles of bias removal, sign reversal, halving, and bias restoration with the tuned constant concealed.

**Affordances.** Powers of two provide exact shared anchors between the coarse reading $k+(u-1)$ and the logarithm. The exponent and fraction fields expose the two parts of that reading. Label the input bit pattern read as an integer $I$ and the integer encoding of $1.0$ as $B$. Before rounding, $B-(I-B)/2=3B/2-I/2$ gives the untuned offset and explains the shift. Returning to the affine scale from the opening gives the reader a first guess to refine.
