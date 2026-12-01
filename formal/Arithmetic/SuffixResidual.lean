import Arithmetic.Suffix

namespace Landfall.SuffixResidual

open Suffix

noncomputable def residual {m : ℕ} (j : Address m) : ℝ :=
  correction (Eve.edge (m + 1) j.val)

theorem residual_formula {m : ℕ} (j : Address m) :
    residual j = Real.logb 2 (1 + j.val / (2 : ℝ) ^ (m + 1)) - j.val / (2 : ℝ) ^ (m + 1) := by
  simp [residual, correction, Eve.edge]

theorem six_bit_residual (j : SixBit.Address) : residual (m := 5) j = SixBit.target j := by
  rw [residual_formula]
  norm_num [SixBit.target, SixBit.point, SixBit.offset]

noncomputable def signedGap (t : ℝ) := Real.logb 2 ((3/2 + t) / (1 + t)) - 1/2

theorem paired_gap {m : ℕ} (s : Tail m) :
    residual (pack true s) - residual (pack false s) = signedGap (s.val / (2 : ℝ) ^ (m + 1)) := by
  let t := s.val / (2 : ℝ) ^ (m + 1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have high : ((pack true s).val : ℝ) / (2 : ℝ) ^ (m + 1) = 1/2 + t := by
    simp [pack, t, pow_succ, add_div]
    field_simp
  have low : ((pack false s).val : ℝ) / (2 : ℝ) ^ (m + 1) = t := by simp [pack, t]
  rw [residual_formula, residual_formula, high, low]
  change _ = signedGap t
  rw [signedGap, Real.logb_div (by linarith : 3/2 + t ≠ 0) (by linarith : 1 + t ≠ 0),
    show 1 + (1/2 + t) = 3/2 + t by ring]
  ring

theorem gap_decreases : StrictAntiOn signedGap (Set.Icc 0 (1/2)) := by
  intro x hx y hy hxy
  have hx' := hx.1
  have hy' := hy.1
  apply sub_lt_sub_right
  apply Real.logb_lt_logb (by norm_num) (div_pos (by linarith) (by linarith))
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

noncomputable def tolerance : ℝ := Real.logb 2 (9/8) / 4

theorem tolerance_pos : 0 < tolerance :=
  div_pos (Real.logb_pos (by norm_num) (by norm_num)) (by norm_num)

theorem gap_endpoints : signedGap 0 = 2 * tolerance ∧ signedGap (1/2) = -(2 * tolerance) := by
  have double : Real.logb 2 (9/8) = 2 * Real.logb 2 (3/2) - 1 := by
    rw [show (9/8 : ℝ) = (3/2)^2 / 2 by norm_num,
      Real.logb_div (by norm_num) (by norm_num), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have ends : Real.logb 2 (4/3) + Real.logb 2 (3/2) = 1 := by
    rw [← Real.logb_mul (by norm_num) (by norm_num), show (4/3 : ℝ) * (3/2) = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num)]
  constructor <;> norm_num [signedGap, tolerance, double] <;> linarith

/-- The chord at 3/2 is the average of log₂ 1 and log₂ 2. -/
theorem midpoint_chord_defect :
    tolerance = (Real.logb 2 (3/2) - (Real.logb 2 1 + Real.logb 2 2) / 2) / 2 := by
  have h := gap_endpoints.1
  simp [signedGap] at h
  rw [Real.logb_one, Real.logb_self_eq_one (by norm_num)]
  linarith

theorem gap_bound {m : ℕ} (s : Tail m) :
    |residual (pack true s) - residual (pack false s)| ≤ 2 * tolerance := by
  rw [paired_gap, abs_le]
  let t := s.val / (2 : ℝ) ^ (m + 1)
  have ht : t ∈ Set.Icc 0 (1/2 : ℝ) := by
    refine ⟨by dsimp [t]; positivity, ?_⟩
    have hs : (s.val : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast s.isLt
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (m + 1))).mpr
    rw [pow_succ]
    linarith
  have e₀ : (0 : ℝ) ∈ Set.Icc 0 (1/2 : ℝ) := by constructor <;> norm_num
  have e₁ : (1/2 : ℝ) ∈ Set.Icc 0 (1/2 : ℝ) := by constructor <;> norm_num
  exact ⟨gap_endpoints.2 ▸ gap_decreases.antitoneOn ht e₁ ht.2,
    gap_endpoints.1 ▸ gap_decreases.antitoneOn e₀ ht ht.1⟩

def Fits (m : ℕ) (quote : Marks → ℝ) (τ : ℝ) : Prop :=
  ∀ a (j : Address m), |quote (observe a j) - residual j| ≤ τ

/-- Only the decoded suffix enters the midpoint of the two possible targets. -/
noncomputable def midpointQuote (m : ℕ) (z : Marks) : ℝ :=
  let s := decodeSuffix m z
  (residual (pack false s) + residual (pack true s)) / 2

theorem midpoint_fits (m : ℕ) : Fits m (midpointQuote m) tolerance := by
  intro a j
  obtain ⟨b, s, rfl⟩ := address_cases j
  have bounds := abs_le.mp (gap_bound s)
  simp only [midpointQuote, reads_suffix, abs_le]
  cases b <;> constructor <;> linarith only [bounds.1, bounds.2]

private theorem pack_zero (m : ℕ) : pack false (0 : Tail m) = (0 : Address m) := by
  apply Fin.ext
  simp [pack]

theorem origin_targets (m : ℕ) :
    residual (0 : Address m) = 0 ∧ residual (pack true (0 : Tail m)) = 2 * tolerance := by
  have zero : residual (0 : Address m) = 0 := by simp [residual_formula]
  have gap := paired_gap (0 : Tail m)
  simpa [pack_zero, zero, gap_endpoints.1] using And.intro zero gap

/-- At *each* offset the origin observation must serve the high address from half a unit left. -/
private theorem origin_bounds {m : ℕ} {quote : Marks → ℝ} {τ : ℝ} (fit : Fits m quote τ) (a : ℝ) :
    2 * tolerance - τ ≤ quote (observe a (0 : Address m)) ∧
      quote (observe a (0 : Address m)) ≤ τ := by
  have low := (abs_le.mp (fit a 0)).2
  have high := (abs_le.mp (fit (a - 1/2) (pack true (0 : Tail m)))).1
  rw [collision, sub_add_cancel, pack_zero, (origin_targets m).2] at high
  rw [(origin_targets m).1, sub_zero] at low
  exact ⟨by linarith only [high], low⟩

theorem attainable_iff (m : ℕ) (τ : ℝ) : (∃ quote, Fits m quote τ) ↔ tolerance ≤ τ := by
  constructor
  · rintro ⟨quote, fit⟩
    obtain ⟨lo, hi⟩ := origin_bounds fit 0
    linarith
  · exact fun h => ⟨midpointQuote m, fun a j => (midpoint_fits m a j).trans h⟩

theorem forced_origin {m : ℕ} {quote : Marks → ℝ} (optimal : Fits m quote tolerance) (a : ℝ) :
    quote (observe a (0 : Address m)) = tolerance := by
  obtain ⟨lo, hi⟩ := origin_bounds optimal a
  linarith

theorem exact_with_parity {m : ℕ} (a : ℝ) (j : Address m) :
    residual (readAddress m (keep (endpoint a)) (observe a j)) = residual j := by
  rw [recovers_address]

end Landfall.SuffixResidual
