import Arithmetic.SternBrocot

namespace Landfall.GaussMinkowskiReview

open SternBrocot

/-- No single fractional-part digit can be issued for the half-open cell of `01`. -/
theorem no_uniform_floor_digit :
    ¬ ∃ d : ℤ, ∀ x ∈ Set.Ico (cell [false, true]).left (cell [false, true]).right,
      ⌊(1 : ℝ) / x⌋ = d := by
  rintro ⟨d, uniform⟩
  have ends : (cell [false, true]).left = 1 / 3 ∧ (cell [false, true]).right = 1 / 2 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.left, Cell.right]
  rw [ends.1, ends.2] at uniform
  have named := uniform (1 / 3) (by norm_num)
  have interior := uniform (2 / 5) (by norm_num)
  norm_num at named interior
  omega

/-- The second branch label of `11` depends on which point is followed, with R at 1/2. -/
theorem itinerary_at_left :
    (cell [true, true]).left = 2 / 3 ∧ farey (2 / 3) = 1 / 2 ∧
      (cell [true, true]).mediant = 3 / 4 ∧ farey (3 / 4) = 1 / 3 := by
  norm_num [cell, Cell.descend, root, Cell.child, Cell.left, Cell.mediant, farey]

/-- A walk with rational log stride admits a rooted monotone reading that passes every tick
    and disagrees with the logarithm in the binade. -/
theorem periodic_walk :
    ∃ f : ℝ → ℝ, CarryClock.Rooted f ∧ MonotoneOn f (Set.Ico 1 2) ∧
      (∀ k, CarryClock.stride f (Real.sqrt 2) (CarryClock.orbit (Real.sqrt 2) k) = 1 / 2) ∧
      f (5 / 4) ≠ Real.logb 2 (5 / 4) := by
  let m := Real.sqrt 2
  have sq : m * m = 2 := Real.mul_self_sqrt (by norm_num)
  have nonneg : 0 ≤ m := Real.sqrt_nonneg _
  have below : (5 : ℝ) / 4 < m := by nlinarith
  have one_lt : 1 < m := by linarith
  have lt_two : m < 2 := by nlinarith
  let f : ℝ → ℝ := fun x => if x < m then 0 else 1 / 2
  have first : CarryClock.step m 1 = m := by simp [CarryClock.step, lt_two]
  have second : CarryClock.step m m = 1 := by norm_num [CarryClock.step, sq]
  have visits : ∀ k, CarryClock.orbit m k = 1 ∨ CarryClock.orbit m k = m := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [CarryClock.orbit_succ]
      rcases ih with h | h
      · exact Or.inr ((congrArg (CarryClock.step m) h).trans first)
      · exact Or.inl ((congrArg (CarryClock.step m) h).trans second)
  refine ⟨f, ⟨by simp [f, one_lt], ?_⟩, ?_, ?_, ?_⟩
  · intro x _
    change (if x < m then (0 : ℝ) else 1 / 2) ∈ Set.Icc 0 1
    split <;> norm_num
  · intro x _ y _ le
    by_cases hy : y < m
    · simp [f, hy, le.trans_lt hy]
    · by_cases hx : x < m <;> norm_num [f, hx, hy]
  · intro k
    change CarryClock.stride f m (CarryClock.orbit m k) = 1 / 2
    rcases visits k with h | h
    · rw [h, CarryClock.stride, first]
      norm_num [f, one_lt, CarryClock.carry, lt_two]
    · rw [h, CarryClock.stride, second]
      norm_num [f, one_lt, CarryClock.carry, sq]
  · have pos : 0 < Real.logb 2 (5 / 4) := Real.logb_pos (by norm_num) (by norm_num)
    simpa [f, below] using pos.ne

end Landfall.GaussMinkowskiReview
