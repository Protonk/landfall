# Clients for *What a Return Remembers*

From the repository root, run `sh clients/check.sh` with the pinned Lean and Rocq toolchains. It compiles and kernel-checks these four pairs. The paper’s reuse note records their hypotheses, the declarations they use and the limits of each result. [Paper](../../papers/return-remembers/README.md) · [Reuse note](../../papers/return-remembers/REUSE.md) · [Toolchain setup](../README.md)

| Comparison | Lean | Rocq |
| --- | --- | --- |
| One-report stride and the five-tick tape | [OpeningStride.lean](OpeningStride.lean) | [OpeningStride.v](OpeningStride.v) |
| A head, its continuation and the handoff | [ContinuationInspection.lean](ContinuationInspection.lean) | [ContinuationInspection.v](ContinuationInspection.v) |
| Settlement of individual payments | [CalledMoves.lean](CalledMoves.lean) | [CalledMoves.v](CalledMoves.v) |
| What a common report word determines | [TagAgreement.lean](TagAgreement.lean) | [TagAgreement.v](TagAgreement.v) |

[When the reports decide](../../papers/coordination/when-the-reports-decide.md) works out the seven-report witness with both bookmark coordinates covered.
