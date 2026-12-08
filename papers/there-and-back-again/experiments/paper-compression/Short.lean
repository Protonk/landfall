import Arithmetic.BookmarkTrace
open Landfall
example {x : ℝ} (hx : 0 < x) (upper : x < 1024 / 729) :
    correction (243 / 256 * x) < correction x := by
  have ⟨span, between, lower⟩ := BookmarkTrace.fourth_certificate upper
  unfold correction
  rw [Real.logb_mul (by norm_num : (243 / 256 : ℝ) ≠ 0) hx.ne']
  have invlog : Real.logb 2 (256 / 243) = -Real.logb 2 (243 / 256) := by
    rw [← Real.logb_inv]
    norm_num
  linarith
