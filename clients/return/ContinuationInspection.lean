import Arithmetic.Continuation.FixedWidth
import Arithmetic.ContinuationMenu
import Arithmetic.ChangeEvaluation
import Arithmetic.CarryCellMidpoint

namespace ContinuationInspection
open Landfall Landfall.CircuitInterface Landfall.PrefixParity Landfall.ChangeEvaluation
theorem width (n b : ℕ) : (∃ p : Handoff n b, p.Correct) ↔ n ≤ b :=
  exact_cost n b

theorem menu {n : ℕ} (T : Finset (Fin n)) (b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool))
       (read : (Fin b → Bool) → BitVec (indexWidth n) → Bool),
       ∀ (x : Fin n → Bool) (i : T), read (send x) (queryAtGap i.val) =
         answer x true (queryAtGap i.val)) ↔ T.card ≤ b :=
  ContinuationMenu.answer_menu_iff T b

theorem separator {n : ℕ} {x y : Fin n → Bool} (h : x ≠ y) :
    let j := queryAtGap (firstDifferingGap x y h)
    answer x true j ≠ answer y true j := first_differing_gap_separates h

theorem head (ds : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    SternBrocot.questionMark (fraction ds x) = (ofDigits ds).apply (SternBrocot.questionMark x) :=
  conjugate ds hx

theorem midpoint_at_twelve :
    CellMidpoint.decodeCell (71 / 120) = ((7, 12), (3, 5)) := by decide +kernel

theorem recover_cell (bit : ℕ → Bool) (N : ℕ) :
    let c := SternBrocot.cell (CarryCells.read bit N)
    CellMidpoint.decodeCell (CarryCellMidpoint.midpoint bit N) =
      (((c.a : ℤ), c.b), ((c.c : ℤ), c.d)) :=
  CarryCellMidpoint.decodeCell_midpoint_read bit N

end ContinuationInspection
