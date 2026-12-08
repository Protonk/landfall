# Landfall

The seven Landfall papers use the shared proof libraries to ask what observations can force on a circle and what their recipients can recover at a handoff. Their antecedent asks how the arithmetic of a floating-point word supplies a ruler. [Earlier *Landfall* manuscript](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md)

**[Read the book (PDF)](papers/book/LANDFALL.pdf)** · [Introduction](papers/book/introduction.md) · [What to bring to each paper](papers/book/prerequisites.md)

The prerequisites are the table of contents. Choose any of the seven papers there. After the papers come the [acknowledgements](papers/book/acknowledgements.md) and the [postscript](papers/book/postscript.md).

Two companions can stay open at your elbow. The [dramatis personae](papers/coordination/dramatis-personae.md) tells you who holds the ruler, chooses the pegs or gives the order. The [guide to the library](papers/book/library.md) explains the two theorem provers, maps the claims of each paper to the proofs, and indexes the declarations by module.

Each [paper’s home](papers/README.md) includes its manuscript, PDF and build command. The [book build](papers/README.md#bind-the-book) typesets the manuscripts with the same print rules as *There and Back Again*. The [client guide](clients/README.md) gives the imports and runnable examples. The [trials plan](papers/coordination/reading-trials.md) records the questions put to readers.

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
