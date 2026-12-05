# Landfall

A slide rule lets you multiply two numbers by adding two lengths. The person who laid out the scale has already done the work of finding the logarithms. A binary floating-point number carries a rough version of that scale in its own digits. Between 1 and 2, the fraction bits of $x$ give $x-1$ as an estimate of $\log_2 x$. Mike Day uses this coarse logarithm as the starting point for a fast reciprocal square root calculation. Landfall follows the error in such an estimate into the next calculation, where someone has to act on it.

In one of our chases the numbers from 1 to 2 lie around a circle, with 2 back at the starting mark. Eve starts at 1 and multiplies by $3/2$ at every move. Whenever the product reaches or exceeds 2, she halves it and Dido counts one turn. Alice tries to keep pace by advancing her marker $7/12$ of a turn per move. For 52 moves she predicts every halving correctly. On move 53 Dido counts the 31st halving, with Alice still a twelfth of a turn short of the mark. Dido can see the error without ever computing a logarithm.

Dido’s old problem was to enclose as much land as possible with a loop of oxhide. For a given length of hide, the circle encloses the greatest area. Trace that circle once in a given time and the traversal of least energy covers equal arcs in equal times. Start Alice beside Eve and give her one fixed advance per multiplication. We have proved in Lean that the only advance that keeps her in Eve’s turn forever is $\log_2(3/2)$. Her mark then reads $\log_2 x$ at every position $x$ Eve visits. We are trying to derive the equal arcs from what Alice must do to catch Eve.

The failure at move 53 rules out one guess. To rule out a whole method of reckoning, we look for two histories that leave the machine with the same record and a move Eve can make in either history that requires different answers. Our longer aim in arithmetic is to show that a polynomial relation over the rationals between $e$ and $\ln 2$, if one exists, would force a machine to identify two such histories.

## What we are after

Dido, the loop she can close with what a machine hands her, and the chase are means. The end is a game in which play forces a mathematical property. So far we score plays: one guess fails at move 53, and two histories need different answers. In the game we intend, a player wins by making something true of whatever is left when play is over, whatever the other player does. The first such property is that there is only one curve along which Alice can catch Eve, $x(t)=2^t$. The last, far off, is that no polynomial with rational coefficients relates $e$ and $\ln 2$. That is an open problem, and the earlier *Landfall* manuscript ended facing it.

The model is the Banach–Mazur game, which Mazur posed in the *Scottish Book*. Two players take turns shrinking an interval, and the question is what one of them can force to be true of the point where the intervals close. Ours would be played with the moves a machine is allowed. The manuscript closed on a game of its own on the binary tree, played with the help of a demon that learns at one tile at a time and cannot add up what it learns. Asking what survives a handoff is our form of that difficulty. The game itself is not built. [Mazur’s game beside a Landfall move](SILENT-MOVES.md#what-can-a-silence-settle) · [The demon](LANDFALL-LEAN-PLAN.md#literary-motivation)

## Shape

Our object is the correction: what Alice must add to the reading the machine gives her for nothing, and what she must keep on record, so that no later move finds her out. We hold it between two things and try to force them together.

**Below it is Day’s line.** The digits of $x$ give $x-1$ at no cost. With the exponent in front, doubling $x$ adds exactly one to the reading, so one line serves every binade, the stretch from one power of two to the next. A straight line closer to $\log_2 x$ exists, but it is wrong at 1 and at 2. Day’s is the only one right at both, and so at every power of two, which are the marks where Dido counts. Lean proves it is the only monotone reading that gives every binary address its own value. Between the ends it falls short of the logarithm, by 0.0861 of a turn at the worst. [`dyadic_marks_force_affine`](formal/Arithmetic/CarryClock.lean#L436) · [Right at both ends, and not the closest line](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/reckoning/DEPARTURE-POINT.md?plain=1#L247-L263) · [The shortfall in the manuscript](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L42-L48)

**Above it is Dido’s measure.** She computes no logarithm. She counts halvings, collects the arcs Alice advances, and holds them to the standard of her own problem, equal arcs in equal times. Lean proves that at the positions Eve visits this standard leaves $\log_2 x$ and nothing else. The counting is the intricate part of this repository: carries, cells of fractions, digits of a continued fraction, parities of prefixes. [`equal_strides`](formal/Arithmetic/CarryClock.lean#L230) · [The timed form of her equality](CARRY-CLOCK.md#the-timed-form-of-didos-equality) · [Carries and cells](CARRY-CELLS.md) · [Digits](GAUSS-MINKOWSKI.md) · [Prefix parities](PREFIX-PARITY.md)

One standard gives both. Equal arcs between the machine’s own marks give Day’s line, and equal arcs between Eve’s arrivals give the logarithm. The correction is where the two disagree. [The machine’s own marks give the other answer](CARRY-CLOCK.md#the-machines-own-marks-give-the-other-answer)

In the squeeze of the calculus a number is caught between two numbers that close on it. Neither of ours is a number. One is a reading with a symmetry: doubling moves it one whole turn. The other is a procedure with a remit: count, collect, and pass only equal arcs. To force them together is to show that a correction which starts from Day’s line and is never caught by Dido’s count can be one thing only, and then to ask what that thing must satisfy.

The two numbers of our aim in arithmetic are already on both sides. Day’s line is furthest from the logarithm at $x=1/\ln 2$, where it gives the logarithm that belongs to $e/2$. Let Eve multiply by $e/2$, and that reading is her advance per move, the number Dido’s count closes on. A polynomial relation between $e$ and $\ln 2$ exists exactly when one exists between Eve’s figure and her advance on that walk. Both facts are short derivations, recorded with the walk. [The walk by $e/2$](RELATION-RUNGS.md#rung-two-the-stride-is-algebraic-over-its-figure)

## State

**Settled, in Lean.** Each side is forced by its own marks. A wrong advance is found out by counting alone: $7/12$ at move 53, and any fraction $p/q$ against multiplication by $a/b$ at every move after $q(a^q+1)$. When $\log_2 m$ is irrational, a machine with finitely many states that advances once per move must treat alike two histories whose later halvings differ. When $m^q=2^p$ the halvings repeat. Shown two marks of one run and nothing else, the best correction Alice can report still misses by $\tfrac14\log_2(9/8)$, and at the origin, where Day’s line is exact, she must report exactly that much. One bit saved before the walk makes her correction exact. [`seven_twelfths_fails`](formal/Arithmetic/CarryClock.lean#L425) · [`figure_deadline`](formal/Arithmetic/ExposureDeadline.lean#L132) · [`finite_machine_merges`](formal/Arithmetic/CarryClock.lean#L573) · [`relation_closes`](formal/Arithmetic/CarryClock.lean#L493) · [`SuffixResidual.attainable_iff`](formal/Arithmetic/SuffixResidual.lean#L116) · [`forced_origin`](formal/Arithmetic/SuffixResidual.lean#L123) · [`exact_with_parity`](formal/Arithmetic/SuffixResidual.lean#L128) · [Audit handoff](AUDIT-HANDOFF.md)

**Live.** Whether one count of Eve’s multiplications runs unbroken from her start, and who holds it. If no count may run longer than twelve moves, the guess of $7/12$ is never found out (a derivation, checked on a recorded run). If one count runs from her start and every move must answer, the curve is forced (Lean). Three questions stand under that one: what Alice may forget, whether a successful chase forces the curve, and what binds the clock to the chase. We also still impose the equal arcs. We have not derived them from the catch. [Questions for the owner](OPEN-QUESTIONS.md) · [A count that restarts](UNBROKEN-COUNT.md#a-count-that-restarts-leaves-an-interval-of-figures-for-ever) · [Keeping count from the root](CHASE-WITNESSES.md#keeping-count-from-the-root) · [What we still impose](CARRY-CLOCK.md#what-is-proposed-and-what-the-chase-already-contains)

**Not built.** The game. A definition of the correction as one quantity that both sides bound, which the circle project called $\delta$ in a squeeze of its own. And the arithmetic end: the walk by $e/2$ can be run, but none of its tests adds two positions or multiplies a position by a reading, and the relation needs both. [The circle project’s squeeze](https://github.com/Protonk/wedoincircles/blob/6a215d98692fc066fc6683216d93f06f3f2a497a/BNHA/hakamada/MEASURE-TWICE.md?plain=1#L78-L93) · [What the walk lacks](RELATION-RUNGS.md#rung-two-the-stride-is-algebraic-over-its-figure) · [Sources](LANDFALL-LEAN-PLAN.md#pinned-source-manuscripts-and-memos)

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
