# Can a peg witness a silent multiplication?

| Reading | Two-copy span exact? | First peg | Held middle mark ($2^q$) | One copy from that mark ($2^q$) | Second peg | Bit at H |
| --- | --- | --- | --- | --- | --- | --- |
| Lower bend | Yes | Miss | $201/128$ | $603/256$ | Hit before arrival | 0 |
| Logarithm | Yes | Hit at endpoint | $216/128$ | $648/256$ | Hit at endpoint | 1 |
| Upper bend | Yes | Hit before arrival | $231/128$ | $693/256$ | Miss | 0 |

Eve’s $3/2$ walk goes from $9/8$ at the tick-2 halving through the silent $27/16$ to $81/64$ at the tick-4 halving. Arrival at a peg counts as a hit. Both rivals read $\log_2 h_\pm(x)$ with $h_\pm(x)=x$ through $3/2$, earning the original $\rho=\log_2(3/2)$. Above $3/2$, $h_-(x)=3/2+2(x-3/2)^2$ and $h_+(x)=2x-h_-(x)=2-2(2-x)^2$. The upper rival increases strictly up to two. The three middle inputs are $201/128,\ 216/128,\ 231/128$. [Admissibility and inputs](formal/Arithmetic/SilentPassage.lean#L43) · [Checked table](formal/Arithmetic/SilentPassage.lean#L135)

Print a lifted mark $q$ as $2^q$, starting locally at $9/8$. The first peg is $27/16$. The fixed two-copy peg is $81/32=648/256$, where all three finish. One copy **from the actual middle mark** gives $603/256,\ 648/256,\ 693/256$ respectively. Even a tally at every peg agrees over the two forward moves, since every peg counts its lifted copies in the same interval. [Placements](formal/Arithmetic/SilentPassage.lean#L119) · [All peg tallies](formal/Arithmetic/SilentPassage.lean#L82) · [Bandle’s argument](CARRY-CLOCK.md#the-timed-form-of-didos-equality)

## What a local strike certifies

Retain a piece $0<\rho<1$. At departure $a$ on the lift, place its copy from the held marker. As the marker travels forward on the unit circle to $b$, a strike occurs for each integer $k$ with $a<a+\rho+k\le b$. The first eligible copy has $k=0$. Thus the peg fires precisely when $s=b-a\ge\rho$, at any forward speed. A strike sets a latch. At move closure, credit any strike at the arrival, fold the latch into a running “all reached” bit, then clear it. If the span continues, arm the next copy while the marker is still held there. [Passage rule](formal/Arithmetic/MovePassage.lean#L13) · [Bit interpretation](formal/Arithmetic/MovePassage.lean#L40)

At the next halving, publish that one bit alongside the existing return record. Dido compares the closing mark minus the opening mark plus one turn with $d\rho$, where a G report gives $d=1$ and H gives $d=2$. If the total is exact and every peg fired, the $d$ nonnegative excesses $s_j-\rho$ sum to zero, so each vanishes. Conversely, equal moves pay the total and fire every peg. For an exact H, a false bit means *both* moves missed equality. The bit alone leaves open which one fell short. [Finite sum](formal/Arithmetic/MovePassage.lean#L59) · [Both return types and the exact H](formal/Arithmetic/MovePassage.lean#L164)

## What reaches Dido at the silent mark?

The first receiver gets $\rho$, the marks $\log_2(9/8),\log_2(81/64)$ and H. The logarithm and upper bend give her identical holdings and opposite verdicts. Even their first-move hits agree. H accounts for two multiplications after the fact. At $27/16$ she hears nothing. [Impossibility proof](formal/Arithmetic/SilentPassage.lean#L157) · [Return interface](SILENT-MOVES.md#counting-between-two-encounters)

The second receiver gets the same holdings plus the bit at H. The upper bend crosses the first peg early, then keeps going to $231/128$. Rearming on that strike would copy from $216/128$. The logarithm lands exactly on the old peg and needs that contact credited before the old test closes.

### The private arrival acknowledgement

The proposed sender is the mechanism that commits Alice’s marker when Eve completes a multiplication. During a called return it holds the marker, makes endpoint contact with the old peg available, and sends a private arrival request to the peg controller. The controller can tell at that closure whether the move halved. It starts the return with the original piece armed and the “all reached” bit true.

1. Latch strikes during the forward sweep. On the arrival request, wait until contact sensing is complete. Credit the old peg if the latch is set or there is contact at the endpoint.
2. Fold that verdict into “all reached”, disarm the old peg and clear the strike latch. At a halving, publish the bit with the existing return record. At a silent arrival, arm one copy from the marker still held there.
3. Acknowledge completion to the sender. Only then may the marker depart. The synchronous return of the handler models this acknowledgement in the trace. Dido hears nothing at the silent arrival.

Sparsø’s four-phase bundled-data handshake supplies the ordering precedent. The sender makes its data valid for the request and the receiver acknowledges after consuming them. The same section describes a data-free synchronization channel. SCXML orders exit actions, transition actions and entry actions, and finishes processing one external event before taking the next. Here the sender must actually hold the marker and give the old sensor time to resolve. An event queue alone cannot impose that physical order. [Sparsø, §2.1.1, Fig. 2.1(a–b), pp. 10–11](https://orbit.dtu.dk/en/publications/introduction-to-asynchronous-circuit-design/) · [W3C SCXML, §3.13 and Appendix D](https://www.w3.org/TR/scxml/)

The owner decision is whether the chase permits this private request and hold through acknowledgement. The existing H report arrives after both moves. Timing a catch would also require the order of Alice’s arrival and Eve’s departure at the encounter. [Event-driven trace](experiments/retained-reading/passage_at_a_silent_move.py#L36) · [Owner question](OPEN-QUESTIONS.md#after-alice-refines-may-eve-demand-a-second-copy-of-the-original-piece)

## Keeping a block binding

Adjacent settled returns form an exact run. After the opening halving, restricting a block of calls to complete returns loses at most one move at either edge. Eve’s $1^k$ blocks suffice **if** her instruction stays binding and each covered return can be settled. Across a handoff inside a span, preserve the piece, opening mark, armed peg, latch, accumulated bit and remaining demand. Refinement must still issue the same fixed reading. Arbitrarily long covered runs then invoke rigidity for that installation. Covered blocks are sufficient and not necessary. Settled returns that open at positions dense in $[1,3/2)$ force the same conclusion with no two of them adjacent, so the remaining demand need not outlast a return. Successes at G returns alone can recur forever. The orbit revisits $(4/3,3/2)$ infinitely often, and each such arrival and the next are halvings. The upper rival passes every such G and fails the H in the table. [Covered-block corollary](formal/Arithmetic/MovePassage.lean#L219) · [Dense openings](formal/Arithmetic/DenseReturns.lean#L32) · [Uniform visits](formal/Arithmetic/ConsecutiveCopies.lean#L23) · [Schedule game](CONSECUTIVE-COPY-TESTS.md) · [Where checked moves must start](DENSE-CHECKS.md)
