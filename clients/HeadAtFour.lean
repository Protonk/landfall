import Arithmetic.Continuation.FixedWidth

namespace HeadAtFour
open Landfall.CircuitInterface Landfall.PrefixParity

private def leftMask (i : Fin 3) : Bool := decide (i.val = 1)
private def rightMask (i : Fin 3) : Bool := decide (i.val = 0)

private theorem masks_differ : leftMask ≠ rightMask := by decide +kernel

private def chosenIndex := queryAtGap (firstDifferingGap leftMask rightMask masks_differ)

theorem heads_and_query :
    digits (List.ofFn leftMask) = [2, 2] ∧ digits (List.ofFn rightMask) = [1, 3] ∧
    chosenIndex.toNat = 4 ∧
    answer leftMask true chosenIndex = false ∧
    answer rightMask true chosenIndex = true := by decide +kernel

theorem widths_at_four (b : ℕ) : (∃ p : Handoff 3 b, p.Correct) ↔ 3 ≤ b :=
  exact_cost 3 b

end HeadAtFour
