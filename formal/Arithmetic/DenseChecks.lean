import Arithmetic.Recognition.DenseStarts
import Arithmetic.ConsecutiveCopies

namespace Landfall.DenseChecks

open CarryClock Finset

local notation "L" => Real.logb 2

/-! The walk by three halves and the bent rival of the halving-endpoint comparison. -/

/-- The bent rival pays its first piece on every move that starts in `[4/3, 3/2]`.
On the walk these are the move out of the first arrival `3/2` and every move
from one halving straight to the next. -/
theorem rival_pays_between_halvings {x : ℝ} (hx : x ∈ Set.Icc (4 / 3 : ℝ) (3 / 2)) :
    stride ConsecutiveCopies.rival (3 / 2) x =
      ConsecutiveCopies.firstPiece ConsecutiveCopies.rival := by
  have piece := ConsecutiveCopies.halving_endpoint_counterexample.2.2.1
  have wraps : ¬ (3 / 2 : ℝ) * x < 2 := by linarith [hx.1]
  have low : (3 / 2 : ℝ) * x / 2 ≤ 3 / 2 := by linarith [hx.2]
  have x0 : x ≠ 0 := by linarith [hx.1]
  have turn : L (3 / 4) + 1 = L (3 / 2) := by
    rw [show (3 / 2 : ℝ) = 3 / 4 * 2 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  rw [piece, stride, step, carry, if_neg wraps, if_neg wraps, ConsecutiveCopies.rival,
    ConsecutiveCopies.rival, ConsecutiveCopies.bend, ConsecutiveCopies.bend, if_pos low,
    if_pos hx.2, show (3 / 2 : ℝ) * x / 2 = 3 / 4 * x by ring,
    Real.logb_mul (by norm_num) x0]
  push_cast
  linarith

/-- Checks confined to moves that start in `[4/3, 3/2]` never recognize the
logarithm, however many of them are made. Each such move ends just after a
halving, and it starts just after one unless it is the move out of `3/2`. -/
theorem halving_pairs_do_not_recognize :
    ¬ Recognizes (3 / 2) {n | orbit (3 / 2) n ∈ Set.Icc (4 / 3 : ℝ) (3 / 2)} := by
  intro recognizes
  obtain ⟨rooted, strict, -, -, wrong, -⟩ := ConsecutiveCopies.halving_endpoint_counterexample
  have eq := recognizes _ rooted strict.monotoneOn fun n hn => rival_pays_between_halvings hn
  exact wrong.ne (eq (orbit_mem (by constructor <;> norm_num) 3))

end Landfall.DenseChecks
