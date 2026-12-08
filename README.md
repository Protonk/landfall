# Landfall

The seven Landfall papers use the shared proof libraries to ask what observations can force on a circle and what their recipients can recover at a handoff. Their antecedent asks how the arithmetic of a floating-point word supplies a ruler. [Earlier *Landfall* manuscript](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md)

- **[There and Back Again: Arithmetic Memory and Logarithmic Rigidity in a Game on the Circle](papers/there-and-back-again/README.md)** starts with Dido’s perimeter and a halfway mark you can place by hand. It follows the multiplication game into arithmetic and brings the reader back to the hoop to judge someone else’s ruler.
- **[What a Return Remembers: Continued Fractions and Logarithmic Rigidity on the Circle](papers/return-remembers/README.md)** starts with an irrational rotation you already know. Listening only at halving arrivals performs one Gauss step and raises the question of what the listener can certify.
- **[Which Number Should Dido Send?](papers/optimal-recovery/README.md)** gives Dido twelve carry bits and one exact rational to send. A silent move on the same walk asks what two exact ruler readings can settle.
- The [untitled paper on rounded laps](papers/footprints/README.md) gives Dido seven sorted departure slips. She recovers the journey and uses the slips to place a mark where Eve has never stood.
- **[What Must Be Put Right](papers/what-must-be-put-right/README.md)** starts with two correct entries of $1/2$. When Dido copies the old value forward, which entry she can repair depends on the order in her hand.
- **[Which Way Is Out?](papers/which-way-is-out/README.md)** gives Eve a signed counter and the reader two pegs. A third lamp lets the reader test where the same reports settle on a strip and on a hoop.
- **[When to Tack: Waves and Wavelets in Paintapu’s field](papers/when-to-tack/README.md)** closes the series with two views of a lit rim. Register the fields, stand watch with two measuring strips, then hand the crew its order and let a partner take the hoops away.

Each paper’s home includes its manuscript, PDF and build command. The [shared dramatis personae](papers/coordination/dramatis-personae.md) traces how Alice, Eve and Dido change jobs across the five papers in the reading trials. The [trials plan](papers/coordination/reading-trials.md) records the questions put to readers. Authors can follow the [recipe for another paper](papers/README.md). The [client guide](clients/README.md) gives public imports, runnable examples and a statement concordance for the [Lean](formal/Arithmetic.lean) and [Rocq](rocq/README.md) libraries.

The five-paper trials compared three pairs of passages with eighteen readers. Four more readers received individual manuscripts or sections in plaintext. [Three-trial report](papers/coordination/five-paper-trials/README.md) · [Luna reader experiment](papers/coordination/five-paper-trials/luna-readers.md) · [Manuscript repairs and sixteen fresh Luna readings](papers/coordination/five-paper-trials/repairs/README.md)

## Reproduce the Lean passes

The Lean project lives in `formal/`, with its toolchain and dependencies pinned. From the repository root, with Git and Elan installed, run the following commands. The build compiles the library, the audit prints declaration types and axioms, and the kernel checker replays the proofs. [Library imports](formal/Arithmetic.lean) · [Declaration audit](formal/Audit.lean)

```sh
cd formal
ulimit -n 16384
export LEAN_NUM_THREADS=3
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Base \
  Mathlib.Tactic.Positivity Mathlib.NumberTheory.Real.Irrational \
  Mathlib.Order.PiLex Mathlib.SetTheory.Ordinal.Arithmetic \
  Mathlib.MeasureTheory.Measure.Dirac \
  Mathlib.MeasureTheory.Constructions.BorelSpace.Real \
  Mathlib.Topology.Instances.AddCircle.Real Mathlib.Data.PNat.Prime \
  Mathlib.Topology.Algebra.Group.SubmonoidClosure \
  Mathlib.Topology.Instances.AddCircle.DenseSubgroup \
  Mathlib.Algebra.Order.Floor.Semifield Mathlib.Analysis.Normed.Group.AddCircle
lake build
lake env lean Audit.lean
lake env leanchecker -v Arithmetic
```

Run `sh clients/check.sh` from the repository root to compile and kernel-check the clients in both provers. For the experimental results and their hypotheses, see the [audit handoff](AUDIT-HANDOFF.md), [research plan](LANDFALL-LEAN-PLAN.md) and [open questions](OPEN-QUESTIONS.md).
