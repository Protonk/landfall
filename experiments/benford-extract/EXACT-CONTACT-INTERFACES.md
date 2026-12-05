# What exact contact requires after `01`

For a terminal score and a scalar rotation, the observation must determine the required correction modulo one, and the actuator must be able to apply it. The two neighboring knots of the installation convey enough information in a finite message on each rational run. An ordinary gap-pulse reader that always terminates cannot obtain the same guarantee on this family. If crossing a stationary peg during a continuous movement counts, a single fixed sweep succeeds without a report. [Terminal criterion](ContactCriterion.lean#L71) · [Symbolic continuation](SymbolicMotion.lean#L173) · [Pulse obstruction](PrefixContact.lean#L77) · [Crossing theorem](ContactCriterion.lean#L96)

## Fix the issue and the verdict

The coarse runner releases on `01`. Keep its measured displacement $d_0=\tfrac12\log_2(3/2)$, its promise `010`, and the numerical peg $T=2d_0$ obtained by doubling its register. Eve then executes the right motion from $5/4$ to the retained parent $3/2$ on her installation $P$. Its actual increment is $r_P=B_P(3/2)-B_P(5/4)$. The marker arrives at $g=d_0+r_P$. The earlier interpolation result gives $e=T-g=B_P(5/4)-d_0\in[0,\delta]$, where $\delta=\tfrac12\log_2(25/24)<1/2$. In the terminal protocols the marker and peg wait during reception and computation, the actuator advances the marker once, and Eve scores the resulting position. The original piece still reads `0100` at four pulses. [Issue and peg](FeedbackRegisters.lean#L93) · [Attained gaps](FeedbackRange.lean#L121) · [Scoring before actuation](FEEDBACK.md#a-scoring-event-on-one-run)

Let $X$ index the legal executions, $O(x)$ the entire observation, and $u(O(x))$ the scalar rotation. Cancelling the prescribed travel in `Meets` gives $[u(O(x))]=[e(x)]$. Thus an observation-only terminal scalar policy exists mathematically exactly when

1. $O(x)=O(y)$ implies $[e(x)]=[e(y)]$.
2. For each realized $x$, the permitted scalar settings include a representative of $[e(x)]$.

If all movements lie in $[0,\delta]$, the unique successful setting is the lifted $e(x)$. The existence proof chooses a representative action per observation. Computing that action before the tick needs a decoder. For a state-dependent action, each observation must admit one legal action that wins on **every** execution giving that observation. For instance, the same instruction to compose the peg with the reversed arrival can move different distances. It requires access to both operands inside the operation. [Lifted criterion](ContactCriterion.lean#L42) · [Common action on an observation class](ContactCriterion.lean#L60) · [Exact-register operation](FeedbackRegisters.lean#L199)

## A crossing during a fixed sweep

Hold the peg stationary and grant a continuous forward traversal of length $\delta$ in one time slot. Install that same length, represented by $(25/24,2)$, before Eve selects $P$. At slot time $s\in[0,1]$ the marker is at $\gamma_P(s)=g+s\delta$. It occupies the peg exactly once, at $s_*=e/\delta$. The interpolation bound places $s_*$ in the slot, including its endpoints. Every traversed displacement lies within the original forward budget. The time $s_*$ is a verifier's witness. The controller simply executes the sweep. [Continuous path and crossing](ContactCriterion.lean#L92) · [Uniqueness on the circle](ContactCriterion.lean#L109)

| Verdict | What the same sweep earns |
| --- | --- |
| Contact anywhere in the closed slot | Every refinement crosses the peg. |
| Contact at one externally chosen tick | The coarse run hits at $s=0$ and immediately leaves. The inserted midpoint hits at $s=1$. No common tick scores both. |
| Stop at first contact | A brake triggered by coincidence would follow the sweep to $s_*$ and then hold. Its terminal position would be $T$. The event detector and authority to stop are additional operations. |

Lean models the brake's trajectory by $g+\min(s\delta,e)$ and proves its behavior on both sides of contact. The formula specifies what a physical brake would have to accomplish. In the earlier `.arrival` and `.corrected` schedules the scorer samples a position at a tick. Intermediate points enter the experiment only when the action is stipulated to traverse them. A moving peg would require a trajectory for Eve as well. [Tick separation](ContactCriterion.lean#L129) · [Triggered stop specification](ContactCriterion.lean#L144)

## An exact message from the motion that ran

Use the same rational-logarithmic `append` actuator as the retained-object control. Eve's installed cell walker moves the frozen piece. From **that same installation** the sender reads the rational knots $a,b$ immediately bracketing $5/4$. The known program fixes the departure rule, the midpoint and the parent. In Python, the sender obtains the pair from the same `MidpointFit` object whose `move` just ran. In Lean, `partitionMotion P` and `describe P` take the same $P$. The bracketing and interpolation lemmas connect the transmitted pair to the actual right increment for every finite rational refinement retaining $3/2$. Substituting a valid packet from the other extreme motion gives a miss in either direction. [Walker and sender](contact_interfaces.py#L74) · [Register interpretation](FeedbackRegisters.lean#L166) · [Swapped-message control](test_contact_interfaces.py)

For $a<b$, reduce $\lambda=(5/4-a)/(b-a)$ to $m/n$. The chord at departure is $(1-m/n)\log_2 a+(m/n)\log_2 b$. Subtracting $d_0$ and clearing the exponent gives the decoder's register

$$
(R,D)=\left(\frac{a^{2(n-m)}b^{2m}}{(3/2)^n},\,2n\right),\qquad e=\frac{\log_2 R}{D}.
$$

At $a=b=5/4$ the decoder takes $m=0,n=1$. The weights give $R=25/24$ and $D=2$. The receiver computes rational powers and divisions from the packet. The actuator takes the occupied marker and this decoded scalar. Only the verifier compares the arrival with the peg. `terminal_run` identifies the original release on every suffix to `01`, the actual arrival, its independently formed register difference with the peg, and the final position. The decoded correction agrees with that difference as a lifted length. [Formula and degeneracy](SymbolicMotion.lean#L57) · [Decoding theorem](SymbolicMotion.lean#L120) · [Terminal return values](SymbolicMotion.lean#L173)

| Moving left knot $t$ | Pair sent | Message length | Decoded $(R,D)$ | Terminal result |
| --- | --- | ---: | --- | --- |
| $1$ | $(1,3/2)$ | 17 bits | $(1,4)$ | $T$ |
| $9/8$ | $(9/8,3/2)$ | 29 bits | $(2187/2048,6)$ | $T$ |
| $5/4$ | $(5/4,5/4)$ | 23 bits | $(25/24,2)$ | $T$ |

The sender pairs the positive numerator and denominator of each knot, then pairs those two naturals. It sends each payload bit $b$, least significant first, as `1,b` and terminates with a `0` tag. Lean proves that the parser returns the intended payload and any unread suffix for every emitted frame. Python also rejects truncated or noncanonical packets. The program is fixed, each message ends on its own bits, and the required payloads have no uniform size bound. Register storage and integer-power work can grow with the denominators. By comparison, a fixed finite report type has finitely many *complete* reports. A binary decision tree of depth $H$ has at most $2^H$ leaves. A binary alphabet alone places neither bound on complete messages. [Framing proof](SymbolicMotion.lean#L76) · [Streaming actuator](SymbolicMotion.lean#L161) · [Unbounded payloads](SymbolicMotion.lean#L206)

The message can forget parts of a path. Adding a traversed vertex at $23/16$ beyond a common bracket $[9/8,11/8]$ leaves the packet unchanged. Conversely, from the packet and the known peg the receiver can reconstruct the exact lifted arrival as $T-e$. The protocol avoids measuring the arrival by acquiring motion information with equivalent content for this calculation. Authentic access to the executed installation and exact actuation of the decoded register are permissions. [Reconstruction theorem](SymbolicMotion.lean#L195) · [Two physical paths](test_contact_interfaces.py#L44)

## Why ordinary gap pulses behave differently

After each ordinary prefix the deterministic receiver either requests the next bit of this stationary gap or stops and selects a scalar. Its entire transcript determines that scalar. Elapsed time, equality tests, motion descriptions and additional actuator operands contribute no information in this model. Suppose it terminates on the coarse zero gap after $h$ zeros. Continuity of the actual moving-knot chord at $t=1$ and its strict increase supply a rational $t>1$ with $0<e(t)<2^{-h}$. Every one of those $h$ pulses agrees, including all earlier stopping decisions. The same rotation cannot equal both corrections modulo one. This proof permits arbitrary real scalar settings and puts no bound on stopping depths on other executions. The witnesses approach $1$ from above. The earlier infinite sequence of distinct gaps approaches the opposite endpoint. [Rational witnesses](PrefixContact.lean#L36) · [Deterministic stopping and impossibility](PrefixContact.lean#L77)

For eight zeros the exact run finds $t=65/64$. Its gap register has scale 62 and power $R=(65/64)^{32}/(3/2)$, with $1<R$ and $R^{256}<2^{62}$. Both this positive gap and zero read `00000000`. The exact register test $R^E=S^D$ decides equality of lifted readings for valid $(R,D),(S,E)$ and separates these two gaps. That comparison is available on symbols and in the verifier. Giving it to the pulse observer would change its input. [Power comparison](SymbolicMotion.lean#L134) · [Eight-pulse witness](test_contact_interfaces.py#L66)

A **known finite family** changes the outcome even with ordinary gap pulses online. Precompute its possible correction registers, grouping equal values by exact rational comparison. Increase the depth until every pair of different settings has different words. A binary cell is eventually narrower than the separation of any two distinct gaps, and a finite family has a common sufficient depth. For all $t\in[1,5/4]$ on the sixteenth grid the program finds depth eight. Mapping the actual gap word to its stored exact scalar then hits every time. Admitting $65/64$ breaks that very lookup on the zero word. This control gives Eve every knot on the announced grid. Bounding the number of knots alone still admits the entire two-knot family $P_t$. A bound on rational denominators in the binade, or a bound on depth in a specified dyadic construction, supplies a finite set of possibilities. [Finite-family theorem](PrefixContact.lean#L115) · [Executable calibration](contact_interfaces.py#L127) · [Removing the bound](test_contact_interfaces.py#L84)

## What the actuator can reach

Each `fromReport` displacement is dyadic, and clearing powers of two leaves any finite list of such advances dyadic. At the inserted midpoint $2\delta=\log_2(25/24)$ is irrational. A positive rational value $m/n$ for that logarithm would force the odd $25^n$ to equal the even $2^m24^n$. Adding an integral winding to a rational still gives a rational. Thus even a controller given the full gap cannot hit that terminal point by finitely many dyadic advances. The exact register $(25/24,2)$ reaches it in one permitted rational-logarithmic advance. The earlier dyadic controller can approach from below and earn every announced finite pulse deadline. A limiting position would need its own scoring event. [Irrationality and winding](ActuatorContact.lean#L12) · [Finite dyadic movements](ActuatorContact.lean#L46) · [Finite-deadline construction](FEEDBACK.md#the-finite-report-continuation)

The maintained grid account identifies which rational settings composition adds. The separate issued-piece experiment starts at the inserted arrival and compares bounded replay, lifted travel and contact during a continuous command. Its replay and traversal permissions are hypotheses of those controls. [Attainable rotations and bounded replay](../../COUNTING-EXTRACT.md)

## Which premises come from the chase?

The gate ties the first quote before the incoming bit and stops on the armed `1`. Its receiver gets the difference and the offered horizon. No finite suffix of `01` takes that runner to $3/2$. SlideRule §5 uses a left-to-right reader that signals completion on significand bits. It gives a precedent for making stopping explicit. It does not assign ordinary gap pulses as the receiver's sole post-travel input. Dido's fixed-perimeter equality also leaves the event of catching Eve unspecified. The experiments grant a separate motion, access to a stationary target, and time before the indicated verdict. Neither an adversary's ability to choose hidden knots of unbounded complexity after departure nor a prohibition on carrying visible construction bits follows from the release. [Gate chronology](../../formal/Arithmetic/Release.lean#L34) · [Finite suffixes](Rendezvous.lean#L621) · [SlideRule §5](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L132-L138) · [Dido's equality](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md?plain=1#L6-L21)

The owner question now asks which event binds, which operation history the receiver loses, and which exact movement can still occur before that event. An obstruction for the intended chase needs a pair of **legal** indistinguishable executions that defeat every common permitted action for its actual verdict. [Which event counts as catching Eve?](../../OPEN-QUESTIONS.md#which-event-counts-as-catching-eve)

## Reproduce

From Landfall with the pinned dependencies built, run

```sh
python3 -B experiments/benford-extract/contact_interfaces.py
python3 -B experiments/benford-extract/test_contact_interfaces.py -v
sh experiments/benford-extract/check-rendezvous.sh
```

This continuation starts at Landfall `0a0741df993953b2c382e0a999f5a5517e2bb677`. The source archive remains benford `d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94`. The four new scratch modules use Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All twelve reproduction commands passed. The build kernel-replayed eleven scratch modules and ran three Lean traces. The fourteen declarations inspected in the contact trace reported only `propext`, `Classical.choice` and `Quot.sound`. Compiled objects are in `formal/.lake/build/benford-extract/`. The eight new Python tests exercise the actual issue, messages, prefix collisions, sweep verdicts and movements. The 726-pair, 59-module audited inventory belongs to the rooted-clock checkpoint. [Full branch reproduction](../../BENFORD-EXTRACT.md#reproduce) · [Executable Lean trace](ContactTrace.lean)
