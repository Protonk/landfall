# How much feedback does the issued mark need?

For the frozen `01` departure, exact steering works if Dido can operate on the arrival and peg themselves. With a fixed finite set of reports selecting preassigned scalar rotations, exact terminal contact fails somewhere even on rational refinements. For each announced finite pulse deadline, one program can choose a sufficient report depth before travel, then reach the target word without passing the peg. At five pulses a fixed forward rotation already suffices. At six pulses every fixed rotation fails on at least one of the two extreme motions. [Exact-object operation](FeedbackRegisters.lean#L199) · [Finite-report obstruction](FeedbackRange.lean#L164) · [Open-loop deadlines](ReportDeadline.lean#L71) · [Executable guarantee](FeedbackRegisters.lean#L306)

The subsequent experiment constructs the exact terminal correction from a finite symbolic description of the motion. It also tests what an ordinary pulse reader can determine at its own stopping time, and what a continuous sweep can achieve before its endpoint. [What exact contact requires](EXACT-CONTACT-INTERFACES.md)

## What each receiver can do

Write $L=\log_2$, $T=L(3/2)$, $d_0=T/2$, $d_1=L(5/4)$ and $\delta=d_1-d_0$. The original course ties the raw register $25/24$, reaches $75/32$ on `01`, and issues their scale-four quotient $V_0=9/4$ with horizon three. It reads `010` and rereads `0100` at four pulses. The experiment retains this measured register. The ordinary real release outputs its decoded displacement and horizon. The Lean guarantee identifies that output on every tape beginning in `01`. [Original issue](AfterRelease.lean#L80) · [Receiver record](pulse_feedback.py#L111)

Dido can prepare the **numerical peg before Eve chooses her motion**. Adding the issued displacement to itself squares its power at the same scale, giving $V_0^2=81/16=2^{4T}$. For the target pulse reader, two exact integer square roots on each of the numerator and denominator recover the scale-one power $3/2$. Its fourth power is checked. This route uses the measured operand. The earlier decoder can also recover the parent ratio from `010` using the installed producer's catalogue. A physical copy, permission to traverse the same segment twice, or an operation placing a peg from its register would each need a chase rule. The physical right-hand interval $[5/4,3/2]$ is still part of Eve's prescribed motion. [Peg identities](ReportDeadline.lean#L9) · [Preparation from the piece](pulse_feedback.py#L18) · [Known-producer decoder](Rendezvous.lean#L117)

| Feedback reaching the correction-setting operation | What happens after Eve's motion | Consequence |
| --- | --- | --- |
| The actual arrival $g$ and target $T$ as operable records | Form the relative phase by reversal and composition, or divide their aligned powers. Append the represented correction. | Exact contact for every refinement with forward budget $\delta$. The previous `finish_travel` prints a comparison bit and then divides the full records. |
| A word $w$ from the observer | The scalar setting is a function of $w$ alone. The actuator adds that setting to the occupied marker. | A fixed finite alphabet cannot guarantee exact contact. A horizon chosen for the announced target word suffices for that pulse verdict. |
| No report | Apply the same admitted dyadic rotation on every run. | $1/128$ guarantees the five-pulse word. It overshoots on the coarse motion. |

The equality $g+(T-g)=T$ follows from ordinary addition. The earlier `shortArc` specifies an operation on two circle points. Its availability in a chase is a separate premise. The logarithmic work here identifies the actual $g$ produced by a physical refinement and the exact range of $T-g$. That range supplies the sharp movement bound and the information obstruction. The observer, actuator and scorer in the experiment consume those quantities at different events. [Retained-object control](refined_travel.py#L9) · [Short-arc theorem](RefinedTravel.lean#L149) · [Sharp forward budget](RefinedTravel.lean#L111)

## Which corrections occur?

For an installed refinement $P$ retaining $3/2$, the right motion reads $r_P=B_P(3/2)-B_P(5/4)$. Starting from the frozen issue gives $g=d_0+r_P$ and $T-g=B_P(5/4)-d_0$. To find its attained values, move the left knot $t$ in $P_t=\{t,3/2\}$ with $1\le t\le5/4$. The endpoints 1 and 2 belong to every installation. These are refinements of the same coarse partition. As $t$ increases, the chord intervals $[t,3/2]$ shrink. The sets of installed vertices need not contain one another. The actual bracketing-knot evaluator gives

$$
q(t)=B_{P_t}(5/4)=
\frac{1/4}{3/2-t}L(t)+\frac{5/4-t}{3/2-t}L(3/2).
$$

At $t=5/4$ the evaluator reads the vertex. The displayed formula gives the same value. Its denominator stays positive throughout the interval, giving continuity. [Knot evaluation and endpoints](FeedbackRange.lean#L17) · [Continuity](FeedbackRange.lean#L60)

The slope of the log chord ending at $3/2$ strictly decreases as its left end moves to the right. The proof uses the strict tangent inequality $\ln z<z-1$ on both sides of the intermediate knot. At the fixed point $5/4$, the chord height is its right endpoint height minus one quarter of its slope. Thus $q$ is strictly increasing from $d_0$ to $d_1$. The intermediate value theorem supplies every correction in $[0,\delta]$, and the earlier interpolation bound contains the gaps of *all* refinements in that interval. [Strict comparison](FeedbackRange.lean#L110) · [Exact attained range](FeedbackRange.lean#L121)

The rational knots $t_n=5/4-1/(4(n+1))$ already require infinitely many distinct corrections. For any fixed departure $x$, exact contact with an applied rotation $u$ requires $[x+u]=[q(t_n)]$ on the circle. These required points have distinct representatives in the same turn. If two indices get the same report, the controller applies the same $u$ and at least one voyage misses. This holds for **any finite report type**, even when the sender knows $t_n$ exactly and the rotations have unlimited magnitude. A deterministic adaptive binary tree of depth $H$ has at most $2^H$ terminal transcripts, by padding each leaf along its own prefix. The result applies when the full transcript determines the net scalar correction. If an independent stopping signal also communicates length, there are at most $2^{H+1}-1$ binary strings of length at most $H$, still a finite report. An instruction taking two held segments as operands can produce different corrections from the same command. [Rational witness and finite alphabet](FeedbackRange.lean#L141) · [Bounded binary protocol](FeedbackRange.lean#L190)

## What a word deadline permits

For every allowed right motion, $g\in[T-\delta,T]$. Since $2(T-\delta)=L(54/25)$ and $2\delta=L(25/24)$, integer comparisons give

$$
54^{64}>2^{71}25^{64},\qquad 3^{128}<2^{203},\qquad 25^{32}>2\cdot24^{32}.
$$

They prove $T-\delta>71/128$, $T<75/128$ and $\delta>1/64$. Adding $1/128$ puts every arrival in $[18/32,19/32)$, the target cell `10010`. This displacement costs less than $\delta$. An arrival already at $T$ moves past it and loses exact contact. For six pulses take the extreme arrivals, separated by $\delta$. If a common rotation put them in the same cell, their fractional parts would differ by less than $1/64$ in absolute value. This difference represents $\delta$ modulo a turn. Both it and $\delta$ lie in $[-1/2,1/2)$, where each circle point has a unique representative. That contradicts $\delta>1/64$ for every common rotation, including rotations with whole turns. [Integer bounds](ReportDeadline.lean#L47) · [Overshoot and modular separation](ReportDeadline.lean#L79)

## The finite-report continuation

1. **Issue and prepare.** Retain the actual piece and its offered horizon. For the announced terminal horizon $k$, construct the target from the measured register. Square its normalized ratio to obtain the target word and a feedback depth $h$. This preparation is independent of the refinement.
2. **Travel.** Eve selects an installed refinement and carries the frozen marker from physical $5/4$ to $3/2$ using its cell increments. The Python program starts the original cell walker at the issued endpoint. The compiled rational program finds the knots $a,b$ bracketing $5/4$. From the whole displacement $L((3/2)/a)$ it subtracts the fraction of $L(b/a)$ already traversed at departure. The remaining complete cell ratios telescope. Lean proves equality with `RefinedTravel.right` for every finite rational refinement containing $3/2$, including a departure exactly at a vertex.
3. **Observe.** The observer holds the actual arrival and peg stationary. It may form their relative record for $e=T-g\in[0,\delta]$ and read $h$ pulses. At scale $D$, square the power, emit a one exactly when it reaches $2^D$, and divide by $2^D$ on a one. Only the word goes to the controller.
4. **Act.** For the word's unsigned binary address $j$, the controller returns the register $(2^j,2^h)$, which represents $u=j/2^h$. The actuator can rotate the occupied marker by this amount. Aligning the register scales affects its representation and preserves the selected displacement. The controller has no input for the peg, arrival or partition.
5. **Score.** Sample the position at the stipulated event. The record retains the issue, gross arrival, report, correction, resulting position and sampled word. The scorer can separately test exact contact, ordinary word agreement and whether the lifted position passed the target. An early score is sampled immediately after travel and kept when later processing finishes. [Rational motion and interpretation](FeedbackRegisters.lean#L161) · [Observer and scalar setting](FeedbackRegisters.lean#L205) · [Python event order](pulse_feedback.py#L120)

The reported word has $j=\lfloor 2^h e\rfloor$ since the entire gap lies in one turn. Consequently $0\le u\le e\le\delta$ and $0\le T-(g+u)<2^{-h}$. To choose $h$, let $l_k$ be the lower edge of the target's $k$-cell. The target lies strictly above it. Equality would require $3^{2^k}=2^j2^{2^k}$, an odd integer equal to an even one. Continue rational squaring until the lower edge $l_h$ of the longer target word satisfies $l_k+2^{-h}\le l_h$. This is the first one after the announced prefix. Since $T-2^{-h}<l_h\le T$ and $T-l_k>0$, the search terminates. Now $g+u$ is above $l_k$ and at or below $T$, so it has the target's $k$ pulses. At an exact boundary, positions arbitrarily close from below may still be in the preceding cell. At $1/2$ the first pulse changes from zero to one exactly at the boundary. [Word address and bound](PulseFeedback.lean#L27) · [Total depth search](PulseFeedback.lean#L50) · [Every real refinement](PulseFeedback.lean#L124) · [Boundary control](ReportDeadline.lean#L126)

The instructions are fixed. The report uses $h$ bits and the dyadic setting has scale $2^h$ and a power with $j+1$ binary digits. Each squared rational can roughly double the operand bit lengths. Python reuses the target remainder, and Lean searches the same decidable edge test by recomputing candidate words. Each observer takes one pair of held records and performs $h$ square-carry steps to issue its single report. This calibration uses $h>k$, so its report length is unbounded across deadlines. The termination proof is for each finite $k$. Translating these arithmetic operations into elapsed pursuit time requires a clock and an actuation rule. [Returned-value theorem](FeedbackRegisters.lean#L306) · [Executable calibration](pulse_feedback.py#L41)

## A scoring event on one run

At $k=6$, $T$ reads `100101`. Its eight-pulse prefix `10010101` puts it at least $1/256$ above the lower six-pulse edge. With $t=5/4$ inserted, the actual gap reports `00000111`. Dido therefore advances $7/256$. Scoring after travel but before that advance records `100011`. Scoring after actuation records `100101`. Both trials finish with the same report and final position, which is still strictly below the peg. The original piece rereads `0100`. This refines the earlier observation that even identical final desks can hide which departure was used. [Checked score order](FeedbackRegisters.lean#L312) · [Earlier timing witness](Rendezvous.lean#L207) · [Exact Python controls](test_pulse_feedback.py)

Two consecutive rational knots, $7/6$ and $19/16$, give different exact gaps and the same eight-bit report `00000101`. The actuator advances $5/256$ on both runs. Both pass the six-pulse test and finish strictly short of the peg. Run the four-knot command below to see both records.

The gate source fixes the pre-bit tie and stops the voyage on the armed `1`. SlideRule proposes observing a computation's own response. Dido's equality concerns the figure of fixed perimeter. None specifies a stationary interval for measuring this gap. This experiment freezes the peg and the arrived marker during observation, then holds the peg fixed while the actuator moves the marker. It grants enough ticks to finish the requested arithmetic before the late score. An unread input suffix performs none of these events. The owner decision concerns which objects and operations survive the handoff, whether movement is available before scoring, and what the score tests. [Original gate chronology](https://github.com/Protonk/landfall/blob/042b9b62d5af5fcdc65f3825f8f511c00e71c1b9/LANDFALL-LEAN-PLAN.md?plain=1#L238-L242) · [Observation proposal](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L148-L154) · [Dido's equality](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/iso/DIDOS-PREROGATIVE.md?plain=1#L6-L21) · [Which event counts as catching Eve?](../../OPEN-QUESTIONS.md#which-event-counts-as-catching-eve)

## Reproduce

From Landfall with the pinned Lean dependencies built, run

```sh
python3 -B experiments/benford-extract/pulse_feedback.py --horizon 6 --knots 4
python3 -B experiments/benford-extract/test_pulse_feedback.py -v
sh experiments/benford-extract/check-rendezvous.sh
```

The original eight checks passed at Landfall `3b7096717ce800782ee4094f1c0727cdbcc851af`. The frozen benford source is `d01812ad2e36d0c5cd6ec07fcdd8e171423e2f94`.

At the feedback checkpoint all ten reproduction commands passed. Lean 4.33.1 with mathlib `0df444a360eaa60ab8c11dca51a86af692955474` compiled seven scratch modules with warnings as errors, kernel-replayed them and ran both Lean traces. The eight declarations inspected in the feedback trace report `propext`, `Classical.choice` and `Quot.sound`. The six earlier Python unit tests and seven new tests passed. The audited 726-pair inventory belongs to the rooted-clock checkpoint. [Current branch reproduction list](../../BENFORD-EXTRACT.md#reproduce) · [Build and replay](check-rendezvous.sh) · [Declarations and executable trace](FeedbackTrace.lean)
