# Landfall

Can a finite machine trying to approximate the logarithm be forced, by the information it has to carry, to trace the exponential curve? This is a working companion to the [published *Landfall*](https://adampunk.com/documents/landfall.pdf).

The first artifact is for the project owner to assess what survives the passage from Dido’s circle to the log-circle and what is worth formalizing in Lean. The [working plan](LANDFALL-LEAN-PLAN.md) starts with a finite example in which the exponential grid is uniquely optimal and identifies what remains to connect that example to Alice’s computation.

Start with [AGENTS.md](AGENTS.md) for the handoff. [OPEN-QUESTIONS.md](OPEN-QUESTIONS.md) is the place to leave questions for the owner.

## Reproduce the Lean passes

With Elan on the path, run the following from this repository. The manifest fixes mathlib and its transitive dependencies.

```sh
cd formal
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Tactic.Positivity Mathlib.NumberTheory.Real.Irrational Mathlib.Order.PiLex Mathlib.SetTheory.Ordinal.Arithmetic
lake build
lake env lean Audit.lean
lake env leanchecker -v Arithmetic
```

The audit prints the theorem statements and their axiom dependencies. `sixBit_optimum` prices the merge on four actual words and `Reader.tagged_sixBits_exact` shows what one retained bit buys. `Partition.minimax` gives the least tolerance over all ordered partitions and all independent real cell charges. `Partition.admits_optimum_iff` characterizes every partition attaining it. `two_cell_split` gives the split at $\sqrt2$. A routing observer at six bits sees exactly the same answers at $181/128$. [Six-bit tests](formal/Arithmetic/Crossings.lean) · [Reader and tag](formal/Arithmetic/SlideRule.lean) · [Partition proofs](formal/Arithmetic/Partition.lean)

The second pass supplies Eve's binade carry from squaring. Delivered on transition three, it lets a real charge fit every entry. Delivered after transition six, it leaves the original sharp error in place. Each finite grid admits a wrong dyadic cut giving identical routing. Agreement by one fixed real cut on every native grid forces the optimal split. Rational charges attain exactly the positive tolerances on the four words. [Delivery interfaces](formal/Arithmetic/Carry.lean) · [Stopping and split identification](formal/Arithmetic/Stopping.lean) · [Rational charges](formal/Arithmetic/RationalCharges.lean)

In the third pass Alice produces the bit herself by dividing $2r+b$ by three. Reading the current quotient preserves the original sharp error. Saving it for one transition permits exact fitting on the four words. Across the whole binade the depth-two quotient routes at $7/4$ and fails on the native input $3/2$. The complete quotient word and final residue recover the input at any depth. [Timing and reassembly theorems](formal/Arithmetic/Division.lean) · [Third-pass assessment](LANDFALL-LEAN-PLAN.md#the-quotient-digit-at-the-merge)

On `00uu0v`, overwriting the quotient on tick five costs $\tfrac14\log_2(1235/1232)$ even though Eve has certified lower throughout `00`. Holding it for the last tick fits any real table on the four words. Across all five-bit prefixes, seven cases distinguish the residue and Eve’s certificate. Exact pricing of one more native bit requires 32. [Last-bit proofs](formal/Arithmetic/LastBit.lean) · [Fourth-pass assessment](LANDFALL-LEAN-PLAN.md#what-the-last-native-bit-costs)

On all 64 addresses, holding the quotient on ticks three and five gives sharp uniform error $D/4$ for $D=\log_2(781/760)$. Every optimal weighting emits a total of $+D/4$ at address zero. Requiring the correct zero raises the price to $D/3$. The pass also prices the four marked addresses and the two seven-label observers using checked rational path products. [Full-grid theorems](formal/Arithmetic/SixBit.lean) · [Origin assessment](LANDFALL-LEAN-PLAN.md#the-price-of-getting-the-origin-right)

Dido can instead bind the quote on a voyage, have Eve supply 1, and score the new quote. On `00000` and `00110` the common sharp price is $\log_2(1235/1232)/4$. Requiring exact earlier quotes doubles the price of the final readings. Holding the fourth quotient through tick five makes all four readings exact. Across the full grid an origin budget $b\ge0$ gives the attained price $\max(D/4,(D-b)/3)$. [Voyage proofs](formal/Arithmetic/Voyage.lean) · [Origin budget](formal/Arithmetic/OriginBudget.lean) · [Assessment](LANDFALL-LEAN-PLAN.md#two-readings-on-one-voyage)

The sign-tree proofs identify the simplest midpoint at each native prefix. Extending the sign name of $\sqrt2$ by a plus at $\omega$ preserves every finite dyadic comparison. The shortest matching name is the real root. In an ordered field extension, a positive infinitesimal perturbation passes the native order probes and its square exceeds two. [Finite names](formal/Arithmetic/SignName.lean) · [Infinite signs and field theorem](formal/Arithmetic/SurrealCut.lean)

Dido now hands the difference of two corrected quotes to a receiver. With overwrite, one weighting can deliver seven correct squaring carries on both five-bit voyages. Pulse eight separates them. Holding the fourth quotient gives two dyadic lengths whose first misses are pulses 11 and 10. At depth $m\ge1$ the first horizon distinguishing every native prefix lies between $2m$ and $2m+3$. The absolute origin quote and a positive infinitesimal give different tests of what the receiver can observe. [Assessment](LANDFALL-LEAN-PLAN.md#when-dido-hands-over-the-measured-segment) · [Handoff and pulse model](formal/Arithmetic/Pulse.lean) · [Voyages](formal/Arithmetic/PulseVoyages.lean) · [Horizon](formal/Arithmetic/PulseHorizon.lean) · [Controls](formal/Arithmetic/PulseControls.lean)

Alice can now use her readable state to arm a release and promise a pulse horizon before Eve supplies the next bit. The five-bit register promises five pulses on the full population. One extra trit lets a navigator promise $m+1$ pulses on the first subsequent 1 after `00` or `11`. Its completed voyages have fair-bit mass $1/2$ and rooted mass $\log_2(10/7)$. For $k\ge1$, agreement at every possible depth-$d$ peg is equivalent to ordinary agreement through $\max(k,d)$ pulses. [Release assessment](LANDFALL-LEAN-PLAN.md#when-alice-calls-the-handoff) · [Gate](formal/Arithmetic/Release.lean) · [Cylinder masses](formal/Arithmetic/ReleaseMass.lean) · [Registered receiver](formal/Arithmetic/Registered.lean)

The receiver obtains the peg $123/256$ by counting back from the half-turn after eight calibration pulses on the held $65/64$ voyage. Splicing the held $77/76$ and navigator $2049/2048$ pieces gives 0 on the first pulse at this peg. The product of their native ratios gives 1. Both pieces meet their nine- and eleven-pulse promises. If the next navigator receives only native words with independent completions, fifteen pulses on each piece first certify the depth-eight sum. [Splice assessment](LANDFALL-LEAN-PLAN.md#calibrating-the-peg-and-splicing-the-rope) · [Calibration and failure](formal/Arithmetic/Splice.lean) · [Possible sums](formal/Arithmetic/Join.lean) · [Sharp precision](formal/Arithmetic/SplicePrecision.lean)

Dido can reverse the held $77/76$ piece. With only its two native pulse streams, a navigator seeing independently completable words waits at every finite depth. With the delivered $9/512$ and its reverse, pulse nine first certifies cell zero. Dido’s record of the reversal certifies it immediately. Under two finite laws with identical whole-word marginals, the same reader’s probability of still waiting after $t$ pairs is $2^{-t}$ or one. [Assessment](LANDFALL-LEAN-PLAN.md#turning-one-piece-around) · [Paired stopping rule](formal/Arithmetic/CarryStop.lean) · [Reversal witnesses](formal/Arithmetic/Reversal.lean) · [Waiting probabilities](formal/Arithmetic/WaitingLaw.lean)

The kernel replay checks the compiled declarations in every project module. [Remaining operational question](OPEN-QUESTIONS.md#the-next-decision-about-alice-and-eve)
