# Landfall

Can a finite machine trying to approximate the logarithm be forced, by the information it has to carry, to trace the exponential curve? This is a working companion to the [published *Landfall*](https://adampunk.com/documents/landfall.pdf).

The first artifact is for the project owner to assess what survives the passage from Dido’s circle to the log-circle and what is worth formalizing in Lean. The [working plan](LANDFALL-LEAN-PLAN.md) starts with a finite example in which the exponential grid is uniquely optimal and identifies what remains to connect that example to Alice’s computation.

Start with [AGENTS.md](AGENTS.md) for the handoff. [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) is the place to leave questions for the owner.

## Reproduce the Lean passes

With Elan on the path, run the following from this repository. The manifest fixes mathlib and its transitive dependencies.

```sh
cd formal
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Tactic.Positivity Mathlib.NumberTheory.Real.Irrational
lake build
lake env lean Audit.lean
lake env leanchecker -v Arithmetic
```

The audit prints the theorem statements and their axiom dependencies. `sixBit_optimum` prices the merge on four actual words and `Reader.tagged_sixBits_exact` shows what one retained bit buys. `Partition.minimax` gives the least tolerance over all ordered partitions and all independent real cell charges. `Partition.admits_optimum_iff` characterizes every partition attaining it. `two_cell_split` gives the split at $\sqrt2$. A routing observer at six bits sees exactly the same answers at $181/128$. [Six-bit tests](formal/Arithmetic/Crossings.lean) · [Reader and tag](formal/Arithmetic/SlideRule.lean) · [Partition proofs](formal/Arithmetic/Partition.lean)

The second pass supplies Eve's binade carry from squaring. Delivered on transition three, it lets a real charge fit every entry. Delivered after transition six, it leaves the original sharp error in place. Each finite grid admits a wrong dyadic cut giving identical routing. Agreement by one fixed cut on every native grid forces the optimal split. Rational charges attain exactly the positive tolerances on the four words. [Delivery interfaces](formal/Arithmetic/Carry.lean) · [Stopping and split identification](formal/Arithmetic/Stopping.lean) · [Rational charges](formal/Arithmetic/RationalCharges.lean)

The kernel replay checks the compiled declarations in every project module. [Second-pass assessment](LANDFALL-LEAN-PLAN.md#when-eve-returns-one-bit) · [Remaining operational question](OPEN-QUESTIONS.md#the-next-decision-about-alice-and-eve)
