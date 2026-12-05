# Landfall

A slide rule lets you multiply two numbers by adding two lengths. The person who laid out the scale has already done the work of finding the logarithms. A binary floating-point number carries a rough version of that scale in its own digits. Between 1 and 2, the fraction bits of $x$ give $x-1$ as an estimate of $\log_2 x$. Mike Day uses this coarse logarithm as the starting point for a fast reciprocal square root calculation. Landfall follows the error in such an estimate into the next calculation, where someone has to act on it.

In one of our chases the numbers from 1 to 2 lie around a circle, with 2 back at the starting mark. Eve starts at 1 and multiplies by $3/2$ at every move. Whenever the product reaches or exceeds 2, she halves it and Dido counts one turn. Alice tries to keep pace by advancing her marker $7/12$ of a turn per move. For 52 moves she predicts every halving correctly. On move 53 Dido counts the 31st halving, with Alice still a twelfth of a turn short of the mark. Dido can see the error without ever computing a logarithm.

Dido’s old problem was to enclose as much land as possible with a loop of oxhide. For a given length of hide, the circle encloses the greatest area. Trace that circle once in a given time and the traversal of least energy covers equal arcs in equal times. Start Alice beside Eve and give her one fixed advance per multiplication. We have proved in Lean that the only advance that keeps her in Eve’s turn forever is $\log_2(3/2)$. Her mark then reads $\log_2 x$ at every position $x$ Eve visits. We are trying to derive the equal arcs from what Alice must do to catch Eve.

The failure at move 53 rules out one guess. To rule out a whole method of reckoning, we look for two histories that leave the machine with the same record and a move Eve can make in either history that requires different answers. Our longer aim in arithmetic is to show that a polynomial relation over the rationals between $e$ and $\ln 2$, if one exists, would force a machine to identify two such histories.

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
