# Reusing the proofs for *What a Return Remembers*

The first client commit builds against the proof libraries from `origin/main` at `48f3ff7d86dc3eb82484bcda3b6c6218857e12b5`. The next commit exposes two Lean facts used by both papers. The clients then use those exports and test a word that decides the winner ahead of the scheduled receiver. [Base-library clients](https://github.com/Protonk/landfall/tree/102effbc293b9d66ad64b49608809c74905d3f5f/clients/return) · [Shared library change](https://github.com/Protonk/landfall/commit/1635799aec37cce2be6469bed288b932fb4b7958) · [Manuscript](WHAT-A-RETURN-REMEMBERS.md)

The shared library guide gives the claim-by-claim correspondence. [The return angle, late questions, recognition and bookmark comparisons](../book/library.md#the-return-clock)

In §6 the H at ticks 4–6 is followed by G. The Lean client computes equal endpoint receipts and the unequal constituent payments on that particular H. The library proves the Day-error decrease for any H followed by G. The verifier uses the tick numbers to exhibit a collision. The listener receives the tags. [Concrete receipt and payments](../../clients/optimal-recovery/DidosNumber.lean#L106) · [General Day comparison](../../formal/Arithmetic/DayComparison.lean#L126)

The floating-point word calculation in §6 follows Coonen and Day for a positive normal input with a biased exponent and an implicit leading one. The old paper’s §13.1 also derives the affine extension from ordered dyadic marks at every depth. Only the one-binade formula is needed to score the two bookmarks.

## Where direct application stopped

The following typed attempt at the base failed because the turn-count identity was private. The successful base client derived the one-report increment by splitting G/H. Publishing the count also lets the original proof of `later_bookmark` translate between its two clocks through the public interface.

```lean
import Arithmetic.HalvingBookmarks
open Landfall HalvingBookmarks
example {first : ℕ} (h : Halves first) (i : ℕ) :
    CarryClock.turns (3/2) (moveAt first i + 1) =
      CarryClock.turns (3/2) (first + 1) + i :=
  Landfall.HalvingBookmarks.count_at h i
```

Two other failed applications can be reproduced by substituting these proof terms for the proofs of the named client statements.

- In Lean's `alternate_of_bounds`, `exact DenseReturns.alternate_calls_force_reading rooted mono start reports` needs `∃ tag, SettledReturn f n tag`. The given `reports` have the gap, total and lower bounds. The missing witness is the list of correctly rearmed contacts for each move. A receiver supplied only endpoint totals cannot manufacture the bit.
- In Rocq's `covered_recognition`, `exact (dense_forces_reading m called f (first_piece f m) hm legal dense records).` needs `pays_on`. The supplied records concern whole returns. Subtracting a lower bound from the exact two-move total supplies the other move's upper bound.

## Replay

With the repository's Lean and Rocq pins installed, run the following from the root. The client script builds and kernel-checks both the existing clients and these four pairs. The continuation check also runs the bookmark trace and the cross-prover handoff. [Pinned setup](../../README.md#reproduce-the-lean-passes)

```sh
export LEAN_NUM_THREADS=3
ulimit -n 16384
(cd formal && lake build && lake env lean Audit.lean && lake env leanchecker -v Arithmetic)
sh clients/check.sh
sh rocq/continuation/check.sh
sh rocq/dense/check.sh
```

To render the reading copy use Pandoc, Python 3.9 or later and the Python package `typst` (tested with Pandoc 3.12.1 and `typst==0.15.2`). The renderer writes `papers/return-remembers/WHAT-A-RETURN-REMEMBERS.pdf`.

```sh
python3 papers/return-remembers/build_return.py
```
