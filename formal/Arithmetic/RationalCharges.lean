import Arithmetic.SquareCarry
import Mathlib.NumberTheory.Real.Irrational

namespace Landfall.SquareCarry

/-- Clearing the denominator of a rational logarithm would identify an odd and an even natural. -/
theorem log_seven_fourths_irrational : Irrational (Real.logb 2 (7 / 4)) := by
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < (q : ℝ) := hq ▸ Real.logb_pos (by norm_num) (by norm_num)
  have hnum : 0 ≤ q.num := (Rat.num_pos.mpr (Rat.cast_pos.mp hpos)).le
  have hcast : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hnum)
  have hexp : Real.logb 2 (7 / 4) * (q.den : ℝ) = (q.num.natAbs : ℝ) := by
    rw [← hq, Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz), hcast]
  have hpow : (7 / 4 : ℝ) ^ q.den = (2 : ℝ) ^ q.num.natAbs := calc
    _ = ((2 : ℝ) ^ Real.logb 2 (7 / 4)) ^ q.den := by
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hexp, Real.rpow_natCast]
  rw [div_pow, div_eq_iff (by positivity)] at hpow
  have hn : (7 : ℕ) ^ q.den = 2 ^ q.num.natAbs * 4 ^ q.den := by exact_mod_cast hpow
  have odd : Odd ((7 : ℕ) ^ q.den) := (show Odd (7 : ℕ) by decide).pow
  have even := ((show Even (4 : ℕ) by decide).pow_of_ne_zero q.den_nz).mul_left (2 ^ q.num.natAbs)
  rw [← hn] at even
  exact (Nat.not_even_iff_odd.mpr odd) even

theorem target48 : sixTarget true false = Real.logb 2 (7 / 4) - 3 / 4 := by
  norm_num [sixTarget, Reader.address, Reader.word, List.foldl, Bool.toNat, correction]

theorem target48_irrational : Irrational (sixTarget true false) := by
  rw [target48]
  simpa using log_seven_fourths_irrational.sub_ratCast (3 / 4 : ℚ)

def RationalFit (τ : ℝ) : Prop :=
  ∃ w : EarlyCharges ℚ, Fits sixTarget (fun u v => (earlyScore w wordCarry u v : ℚ)) τ

/-- Every positive tolerance is attainable; the address 48 excludes tolerance zero. -/
theorem rational_fit_iff (τ : ℝ) : RationalFit τ ↔ 0 < τ := by
  constructor
  · rintro ⟨w, hw⟩
    have h := hw true false
    have hn := target48_irrational.ne_rat (earlyScore w wordCarry true false)
    exact (abs_pos.mpr (sub_ne_zero.mpr hn)).trans_le h
  · intro hτ
    have approx (u v : Bool) : ∃ q : ℚ, |sixTarget u v - (q : ℝ)| ≤ τ := by
      obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show sixTarget u v - τ < sixTarget u v by linarith)
      exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    choose t ht using approx
    refine ⟨lookup t, fun u v => ?_⟩
    simp only [lookup_score, wordCarry_eq]
    exact ht u v

theorem rational_infimum : IsGLB {τ : ℝ | RationalFit τ} 0 := by
  have h : {τ : ℝ | RationalFit τ} = Set.Ioi 0 := Set.ext (fun τ => rational_fit_iff τ)
  rw [h]
  exact isGLB_Ioi

end Landfall.SquareCarry
