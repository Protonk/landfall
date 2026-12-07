import Arithmetic.Probes

namespace Landfall.DayComparison

local notation "L" => Real.logb 2

theorem advance_difference (u v : ℝ) :
    correction v - correction u = (L v - L u) - (v - u) := by
  unfold correction
  ring

end Landfall.DayComparison
