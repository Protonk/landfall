import Arithmetic.Bookmarks.DayDifference
import Arithmetic.Pulse
import Arithmetic.Bookmarks.Receiver

namespace Landfall.BookmarkReceiver

theorem above_iff {r t : ℚ} (hr : 0 < r) (ht : 0 ≤ t) :
    above r t = true ↔ (t : ℝ) ≤ Real.logb 2 r := by
  have rpos : (0 : ℝ) < r := by exact_mod_cast hr
  have logs := Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (pow_pos (by norm_num : (0 : ℝ) < 2) t.num.toNat) (pow_pos rpos t.den)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at logs
  have num : (t.num.toNat : ℝ) = t.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ht)
  have den : (0 : ℝ) < t.den := by exact_mod_cast t.den_pos
  simp only [above, decide_eq_true_eq]
  rw [Rat.cast_def t, div_le_iff₀ den, mul_comm (Real.logb 2 _), ← num]
  exact_mod_cast logs.symm

/-- Half-open log enclosure and its exact width after a given number of splits. -/
theorem logCell_spec {r : ℚ} (hr : r ∈ Set.Ico 1 2) (n : ℕ) :
    let c := logCell r n
    0 ≤ c.lo ∧ (c.lo : ℝ) ≤ Real.logb 2 r ∧ Real.logb 2 r < (c.hi : ℝ) ∧
      c.hi - c.lo = (1 / 2 : ℚ) ^ n := by
  have pos := zero_lt_one.trans_le hr.1
  have mem := Pulse.log_normalized (x := (r : ℝ)) ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  induction n with
  | zero =>
    simpa [logCell] using And.intro (by decide : (0 : ℚ) ≤ 0)
      (And.intro mem.1 (And.intro mem.2 (by norm_num : (1 : ℚ) - 0 = 1)))
  | succ n ih =>
    obtain ⟨lo, low, high, width⟩ := ih
    let c := logCell r n
    let mid := (c.lo + c.hi) / 2
    have inc : c.lo < c.hi := by
      have h : 0 < c.hi - c.lo := width.symm ▸ (by positivity : 0 < (1 / 2 : ℚ) ^ n)
      linarith
    have midpos : 0 ≤ mid := by dsimp [mid]; linarith [show 0 ≤ c.lo from lo]
    change 0 ≤ (c.bisect r).lo ∧ ((c.bisect r).lo : ℝ) ≤ _ ∧ _ < ((c.bisect r).hi : ℝ) ∧
      (c.bisect r).hi - (c.bisect r).lo = _
    by_cases h : above r mid = true
    · simp only [Cell.bisect, show (c.lo + c.hi) / 2 = mid from rfl, h, if_true]
      refine ⟨midpos, (above_iff pos midpos).mp h, high, ?_⟩
      rw [pow_succ, ← width]
      dsimp [mid, c]
      ring
    · have upper := lt_of_not_ge (mt (above_iff pos midpos).mpr h)
      simp only [Cell.bisect, show (c.lo + c.hi) / 2 = mid from rfl, if_neg h]
      refine ⟨lo, low, upper, ?_⟩
      rw [pow_succ, ← width]
      dsimp [mid, c]
      ring

/-- Orient the difference from first to second, retaining their names when b < 1. -/
theorem signed_difference {x b : ℚ} (hx : 0 < x) (hb : 0 < b) :
    let gap := Real.logb 2 (orderedRatio b : ℝ) - ((|b - 1| * x : ℚ) : ℝ)
    correction ((b * x : ℚ) : ℝ) - correction (x : ℝ) = if b < 1 then - gap else gap := by
  have xpos : (0 : ℝ) < x := by exact_mod_cast hx
  have bpos : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [DayComparison.advance_difference, Rat.cast_mul, Real.logb_mul bpos.ne' xpos.ne']
  by_cases lt : b < 1
  · have le : b ≤ b⁻¹ := lt.le.trans ((one_le_inv₀ hb).mpr lt.le)
    simp only [if_pos lt, orderedRatio, max_eq_right le, Rat.cast_inv, Real.logb_inv,
      abs_of_neg (sub_neg.mpr lt), Rat.cast_neg, Rat.cast_sub, Rat.cast_one]
    ring
  · have ge := le_of_not_gt lt
    have le : b⁻¹ ≤ b := ((inv_le_one₀ hb).mpr ge).trans ge
    simp only [if_neg lt, orderedRatio, max_eq_left le, abs_of_nonneg (sub_nonneg.mpr ge),
      Rat.cast_sub, Rat.cast_one]
    ring

end Landfall.BookmarkReceiver
