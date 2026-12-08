# Reusing the proofs for *What a Return Remembers*

The first client commit builds against the proof libraries from `origin/main` at `48f3ff7d86dc3eb82484bcda3b6c6218857e12b5`. The next commit exposes two Lean facts used by both papers. The clients then use those exports and test a word that decides the winner ahead of the scheduled receiver. [Base-library clients](https://github.com/Protonk/landfall/tree/102effbc293b9d66ad64b49608809c74905d3f5f/clients/return) · [Shared library change](https://github.com/Protonk/landfall/commit/1635799aec37cce2be6469bed288b932fb4b7958) · [Manuscript](WHAT-A-RETURN-REMEMBERS.md)

| Claim and hypotheses in the new paper | Lean | Rocq |
| --- | --- | --- |
| A genuine report from a witnessed halving rotates normalized log phase by the negative Gauss tail. On the rooted three-halves walk the positive representative is $2-1/\theta$. | **Client derivation.** Apply `CarryClock.log_orbit` at both ends, remove an integral number of ticks and use the landing band to take the fractional part. At base, `public_report` supplied the two cases. **Shared change.** `HalvingBookmarks.turns_at_report` and `endpoint_band` now also serve the old bookmark and enclosure proofs. [OpeningStride](../../clients/return/OpeningStride.lean) | **Client derivation.** `opener_stride` takes a positive stride and the one-wrap displacement as hypotheses. `Dense.Coordinates.phase_translate` removes the integer. This statement takes the displacement as input. [OpeningStride](../../clients/return/OpeningStride.v) |
| The bent ruler passes every halving-endpoint total and fails the first move of the displayed H. | **Direct.** `three_arrivals` and `halving_endpoint_counterexample` use the same fixed strictly increasing ruler. The silent-mark test compares its first piece, both endpoints and the tag. [ConsecutiveCopies](../../formal/Arithmetic/ConsecutiveCopies.lean) · [SilentPassage](../../formal/Arithmetic/SilentPassage.lean) | The specific bend and its universal endpoint test use the paper calculation here. |
| Positive heads act on a free tail. Five rooted carries give three cell cuts but only two certified digits for an irrational candidate. | **Direct and client.** `ChangeEvaluation.conjugate` works on $[0,1]$. `CarryRateDigits.digit_closure` gives the closing tick. The client computes the two words and proves the first two floors and the lower bound on the third in the open cell. [Head action](../../clients/return/ContinuationInspection.lean) · [Carry and digit tests](../../clients/return/OpeningStride.lean) | `HeadAction.scaled_action` relates the query integer to the rational action at the two permitted tails. `Examples.two_heads` computes the collision. The client computes the five actual bits and derives the digit bounds *given* the open interval. The carry-to-refinement reader and the real question-mark conjugacy are Lean results. [Five bits](../../clients/return/OpeningStride.v) |
| $S-1$ bits for all positive compositions of public $S\ge1$. Appending 2 separates any two masks. A public menu of $t$ prefix lengths costs $t$ bits. | **Direct.** `exact_cost`, `first_differing_gap_separates`, `answer_menu_iff`. Here $n=S-1$, zero-based gap $i$ gives integer bit $S-i$, and the late decoder sees the record and query. [Typed statements](../../clients/return/ContinuationInspection.lean) | **Direct.** `Handoff.exact_cost` accepts both continuations. `highest_differing_bit_separates` computes a separating index by taking the highest differing output bit. The public-menu theorem and the least-input-gap specification are in Lean. [Typed statements](../../clients/return/ContinuationInspection.v) |
| One exact reduced midpoint recovers both determinant-one endpoints. With the tick, subsequent carries resume the cell. | **Direct.** The client decodes $71/120$ and applies `decodeCell_midpoint_read` even to arbitrary Boolean tapes. Resumption on a producing walk uses a positive elapsed tick. [Midpoint client](../../clients/return/ContinuationInspection.lean) · [CarryCellMidpoint](../../formal/Arithmetic/CarryCellMidpoint.lean) | Paper derivation from $bc-ad=1$. |
| A rooted nondecreasing scale is recognized exactly at dense individual departures, with $1<m<2$ and irrational log stride. | **Direct.** `DenseChecks.recognizes_iff_dense` uses ordered hops for forcing and a translated tent sum for its converse. [DenseStarts](../../formal/Arithmetic/Recognition/DenseStarts.lean) | **Direct.** `Dense.Criterion.recognizes_iff_dense`. The paper uses the right-limit argument of `Dense.Forcing`, including recovery of the assigned values. [Forcing](../../rocq/dense/Forcing.v) · [Criterion](../../rocq/dense/Criterion.v) |
| A true held-arrival bit and an exact total certify every constituent payment. Settlement on alternate called returns forces the ruler. | **Direct and client.** `paid_on_called_move` accepts the physical arming premise for the private contacts and the public acceptance test, including boundary pieces. `alternate_of_bounds` gives an alternative mathematical input for an interior piece, constructing contacts from per-move lower bounds. The 24-notch resets are finite arithmetic on paper. The scheduling and density proof uses `HalvingVisits.spaced_openings_dense` in `DenseReturns.alternate_calls_force_reading`. [CalledMoves](../../clients/return/CalledMoves.lean) | **Client derivation.** The G equality or the H lower bounds and sum imply `pays_on`. The client requires density of the covered departures. The one-toggle scheduling theorem is in Lean. [CalledMoves](../../clients/return/CalledMoves.v) |
| Two ordered, distinct bookmarks are identified by roles. A late word forces a common strict winner over all compatible rooted openings. | **Client derivation.** `pair_record` gives identical public states on the same word and selection offset. Combine `verdict_eventually` for one witness with `verdict_sound` for every compatible witness. `seven_tags_force_first` shows the converse inference from an undecided receiver fails at tick 6. [TagAgreement](../../clients/return/TagAgreement.lean) | **Client derivation.** `Soundness.named_order` gives agreement on a compatible finite prefix when the distinct handles yield a definite winner. Pointwise termination is proved in Lean. The separate trace regressions in both provers verify the opposite rooted winners and the fourth H with the saved bound. [TagAgreement](../../clients/return/TagAgreement.v) · [Rocq trace](../../rocq/Trace.v) · [Lean trace](../../formal/Arithmetic/BookmarkTrace.lean) |
| G–H–H has no uniform deadline and its occurrence mean diverges. | **Paper proof** adapting *There and Back Again* §§12.5–12.6, from the tie cell, equidistribution and disjoint groups of convergent depths for the report angle. Lean's eventual verdict gives an upper bound on each semantic wait. | **Paper proof.** The limiting average counts eligible openings, one vote per opening. |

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
