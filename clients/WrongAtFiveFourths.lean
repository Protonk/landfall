import Arithmetic.Recognition.OrderedHops

open Landfall.CarryClock Landfall.DenseChecks

theorem misplaced_five_quarters_fails_a_call {f : ℝ → ℝ} {m : ℝ} {calls : Set ℕ}
    (hm : m ∈ Set.Ico (1 : ℝ) 2) (root : Rooted f)
    (order : MonotoneOn f (Set.Ico 1 2)) (starts : DenselyChecked m calls)
    (wrong : f (5 / 4) ≠ Real.logb 2 (5 / 4)) :
    ∃ n ∈ calls, stride f m (orbit m n) ≠ f m - f 1 := by
  by_contra no_failure
  have passed (n : ℕ) (selected : n ∈ calls) : stride f m (orbit m n) = f m - f 1 := by
    by_contra missed
    exact no_failure ⟨n, selected, missed⟩
  have whole := (dense_checks_force_reading hm root order starts passed).2
  exact wrong (whole (show (5 / 4 : ℝ) ∈ Set.Ico 1 2 by
    constructor <;> norm_num))

#print axioms misplaced_five_quarters_fails_a_call
