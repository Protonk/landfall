# Landfall

## Aim

We want to build a game in which a player, using the operations available to a machine, can force a mathematical property of what remains at the end of play. In the Banach–Mazur game from the *Scottish Book*, two players take turns narrowing an interval, and a winning strategy brings the outcome into a prescribed set however the opponent chooses to move. Our game takes the form of a chase. We want the operations that let Alice catch Eve, even when Alice keeps entering wrong figures, to force her successful plays onto the exponential curve $x=2^t$, where $t$ is Alice’s reading in turns. [Mazur’s game and a Landfall move](SILENT-MOVES.md#what-can-a-silence-settle)

The original *Landfall* manuscript ends facing an open problem in arithmetic. Our longer aim is to prove that $e$ and $\ln 2$ are algebraically independent by showing that any polynomial relation over the rationals between them would force the machine to identify two histories that Eve can still tell apart. The witness we seek is a move she can make in either history, after Alice has committed to the same record in both, for which the correct answers differ. [The arithmetic argument we seek](RELATION-RUNGS.md#one-question-on-every-rung)

## Means

A slide rule lets you multiply two numbers by adding two lengths because someone has already done the work of laying out the logarithmic scale. A binary floating-point number carries a rough version of that scale in its own digits. Between 1 and 2 the fraction bits of $x$ read $x-1$, the unique straight line that agrees with $\log_2 x$ at both ends, and the exponent carries that construction from one power of two to the next so that doubling adds one to the reading. Mike Day uses this coarse logarithm to start a fast reciprocal square root calculation. We follow the correction Alice makes to that first reading and the record she hands to whoever must act on it next. The manuscript gave this difficulty to a demon that could learn something at each tile of a binary tree and had to find a way to bring those observations together. [Day’s line](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/DEPARTURE-POINT.md?plain=1#L247-L263) · [The demon](LANDFALL-LEAN-PLAN.md#literary-motivation)

Dido’s old problem was to enclose as much land as possible with a loop of oxhide. Catherine Bandle gives a buyer’s reason to care about the answer. A merchant offers us an island and quotes its circumference $L$. If he claims more than $L^2/(4\pi)$ in area, his own figure gives him away. A circular island would attain that bound. The same length of shore could enclose a narrow strip, so the merchant still has his acreage to prove. [Bandle, “Dido’s Problem and Its Impact on Modern Mathematics,” *Notices of the American Mathematical Society* 64(9), October 2017, pp. 980–984, at p. 980](https://doi.org/10.1090/noti1576)

On the proposed walk Dido makes her loop from the arcs Alice hands her. Picture the numbers from 1 to 2 laid around a circle, with 2 back at the starting mark. Eve sets out from 1 and multiplies her position by the same figure between 1 and 2 at every move while Alice advances her marker to keep pace. Whenever the product reaches or exceeds 2, Eve halves it and Dido counts one turn. Of all ways to trace that circle once in a given time, the traversal of least energy covers equal arcs in equal times. Taking Eve’s multiplications as equal ticks gives Dido a way to test Alice’s advances against that equality. If Alice’s claimed stride times the number of moves falls short of the turns Dido has counted, Dido can reject the figure. A receiver who learns at each move whether Eve halved can narrow the possible strides to an interval between two fractions and read off continued-fraction digits as they become certain. [Dido’s timed equality](CARRY-CLOCK.md#the-timed-form-of-didos-equality) · [Reading a stride from the halvings](CARRY-CELLS.md#issuing-and-resuming-continued-fraction-digits)

## Status

On the $3/2$ walk, arbitrarily long spans of exact advance identify the first piece’s rate. Arbitrarily long runs in which each multiplication pays that piece identify a fixed monotone reading throughout $[1,2)$. One strictly increasing rival passes every comparison between halved endpoints and fails both individual comparisons from tick 2 to tick 4. [The three arrivals and the schedule game](CONSECUTIVE-COPY-TESTS.md) · [Declaration audit and commands](AUDIT-HANDOFF.md#a-long-span-and-a-long-run)

On every walk whose stride is irrational, checks of single moves admit only the logarithm exactly when the checked moves start at positions dense in $[1,2)$. Checking every other move is enough. Checking every move that runs from one halving straight to the next is not, and no total between post-halving arrivals fixes the reading above Eve’s multiplier. A reading other than the logarithm fails every move that starts in some interval. [Where the checked moves must start](DENSE-CHECKS.md) · [Declaration audit and commands](AUDIT-HANDOFF.md#where-the-checked-moves-start)

We have proved in Lean what equal spacing requires of a scale, both at the marks the machine can name and at the positions Eve visits. A monotone scale that gives the binary address marks their evenly spaced values at every depth reads $x-1$ throughout the interval from 1 to 2. On Eve’s walk, if Alice starts beside her at 1 and advances by an equal arc at every multiplication while staying within Eve’s turn, her mark reads $\log_2 x$ at every position $x$ Eve visits. The correction we are after is the distance in turns between those two readings. [The binary marks](formal/Arithmetic/CarryClock.lean#L436) · [The multiplication walk](formal/Arithmetic/CarryClock.lean#L230)

When Eve multiplies by $3/2$ and Alice allows $7/12$ of a turn per move, Alice predicts every halving correctly for 52 moves. On move 53 Dido counts the 31st halving with Alice still a twelfth of a turn short. More generally, for a rational multiplier $a/b$ strictly between 1 and 2, Lean gives a deadline for any fixed rational advance $p/q$. At every move after $q a^q+q$, Alice is outside Eve’s turn. That deadline counts from Eve’s start. However long Eve keeps walking, Dido can take any stretch of at most twelve moves and find a fresh starting mark within the turn from which $7/12$ fits the halving count for that stretch. [The 53rd move](CARRY-CLOCK.md#a-succession-of-lucky-wrong-figures) · [The deadline](formal/Arithmetic/ExposureDeadline.lean#L132) · [The calculation for a restarted count](UNBROKEN-COUNT.md#a-count-that-restarts-leaves-an-interval-of-figures-for-ever)

In the two-mark experiment Alice sees the same marked edges at $x=1$ and $x=3/2$ because the addresses are measured from different departures. To minimize her worst error she must add $\tfrac14\log_2\tfrac98$ even at 1, where Day’s line was already exact, while one bit saved from the departure lets her recover the exact correction on every run. On the multiplication walk, if a positive integer power of Eve’s multiplier is an integer power of two, her halvings repeat. When its logarithm to base two is irrational, Lean proves that a machine with finitely many states, taking one step per move from its stored state alone, must eventually identify two histories whose future halvings differ. [The two-mark experiment](formal/Arithmetic/SuffixResidual.lean#L116) · [Recovery from the departure bit](formal/Arithmetic/SuffixResidual.lean#L128) · [Relations and finite machines](CARRY-CLOCK.md#a-relation-closes-the-walk)

Day’s line falls furthest below the logarithm at $x=1/\ln 2$, where the shortfall is about $0.0861$ of a turn. The line itself reads $1/\ln 2-1$ there, which is also the stride $\theta$ of Eve’s walk with multiplier $m=e/2$. Since $e=2m$ and $\ln 2=\frac{1}{1+\theta}$, substitution and clearing denominators turn a polynomial relation over the rationals between the multiplier and its stride into one between $e$ and $\ln 2$, and conversely. [The calculation for the walk by $e/2$](RELATION-RUNGS.md#rung-two-the-stride-is-algebraic-over-its-figure)

## Questions

Does one count of Eve’s multiplications run unbroken from her start through every handoff and gate, and who holds it? If Dido keeps the first measured piece through a handoff, the place where the count began fixes how many copies she would lay against a later arrival at the original rate. We need a move that entitles Eve to call for those copies after Alice refines, and a deadline Eve can bring about while Alice is still computing. Would meeting every such demand force Alice to cover equal arcs between successive arrivals? [Questions for the owner](OPEN-QUESTIONS.md) · [Keeping count from the root](CHASE-WITNESSES.md#keeping-count-from-the-root)

Day’s line fixes where Alice begins, and Dido’s measurements constrain the correction she can accept. What quantity could both players bound, so that bringing the bounds together would identify the correction that survives every move? On the walk by $e/2$, turning the arithmetic relation into a test of play also requires a way to form the terms of a polynomial. How could a player add two positions, multiply a position by a reading, or multiply two readings using the records the players can hand one another? [The circle project’s bounds](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/BNHA/hakamada/MEASURE-TWICE.md?plain=1#L78-L93) · [Operations for the arithmetic game](RELATION-RUNGS.md#rung-two-the-stride-is-algebraic-over-its-figure)

<a id="reproduce-the-lean-passes"></a>

<details>
<summary>Reproduce the Lean passes</summary>

From the repository root, with Git and Elan on the path, run the following commands in order.

```sh
cd formal
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Tactic.Positivity Mathlib.NumberTheory.Real.Irrational Mathlib.Order.PiLex Mathlib.SetTheory.Ordinal.Arithmetic Mathlib.MeasureTheory.Measure.Dirac Mathlib.MeasureTheory.Constructions.BorelSpace.Real Mathlib.Topology.Instances.AddCircle.Real Mathlib.Data.PNat.Prime Mathlib.Topology.Algebra.Group.SubmonoidClosure Mathlib.Topology.Instances.AddCircle.DenseSubgroup
lake build
lake env lean Audit.lean
lake env leanchecker -v Arithmetic
```

For a kernel replay that reaches the open-file limit, the verified settings are a soft limit of 16384 and `LEAN_NUM_THREADS=3`. The audit handoff records the checks for individual results. [Replay settings](audits/ASTRA-LOOPBACK-RESPONSE.md#verification) · [Audit handoff](AUDIT-HANDOFF.md) · [Earlier experiment commands and inventory checks](https://github.com/Protonk/landfall/blob/ae70d563ebc4b7cfc3b01ab2b16d7dbaa4c414ca/README.md#reproduce-the-lean-passes)

</details>
