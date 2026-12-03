import Arithmetic.CarryClock

/-! Finite stride variance from exact carry bits and cells of lifted endpoint readings. -/
namespace Landfall.StrideVariance

open Finset

noncomputable def mean (n : ℕ) (s : ℕ → ℝ) : ℝ := (∑ k ∈ range n, s k) / n

noncomputable def variance (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  mean n (fun k => (s k - mean n s) ^ 2)

private theorem about_center {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) (b : ℝ) :
    mean n (fun k => (s k - b)^2) = variance n s + (mean n s - b)^2 := by
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [variance, mean, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  field_simp
  ring

theorem variance_nonneg (n : ℕ) (s : ℕ → ℝ) : 0 ≤ variance n s :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem variance_eq_zero_iff {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    variance n s = 0 ↔ ∀ k < n, s k = mean n s := by
  change _ ↔ ∀ k < n, s k = (∑ i ∈ range n, s i) / n
  rw [← CarryClock.energy_eq_iff s hn]
  have h := about_center hn s 0
  simp only [sub_zero, mean] at h
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [nz] at h
  constructor
  · intro zero
    rw [zero] at h
    linarith
  · intro eq
    have product : variance n s * (n : ℝ)^2 = 0 := by linarith
    exact (mul_eq_zero.mp product).resolve_right (pow_ne_zero _ nz)

private theorem mean_abs_le {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    mean n (fun k => |s k|) ≤ Real.sqrt (mean n (fun k => s k ^ 2)) := by
  have bound := CarryClock.energy (fun k => |s k|) n
  simp only [sq_abs] at bound
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply Real.le_sqrt_of_sq_le
  rw [mean, mean, div_pow, div_le_div_iff₀ (sq_pos_of_pos pos) pos]
  nlinarith [mul_le_mul_of_nonneg_right bound pos.le]

private theorem deviation_le {n : ℕ} (hn : 0 < n) (s t : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (close : ∀ k < n, |s k - t k| ≤ η) :
    Real.sqrt (variance n s) ≤ Real.sqrt (variance n t) + η := by
  let b := mean n t
  have point (k : ℕ) (hk : k < n) : (s k - b)^2 ≤ (|t k - b| + η)^2 := by
    rw [← sq_abs (s k - b)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    linarith [abs_sub_le (s k) (t k) b, close k hk]
  have bound : mean n (fun k => (s k - b)^2) ≤ mean n (fun k => (|t k - b| + η)^2) :=
    div_le_div_of_nonneg_right (sum_le_sum (fun k hk => point k (mem_range.mp hk))) (Nat.cast_nonneg _)
  have expand : mean n (fun k => (|t k - b| + η)^2) =
      variance n t + 2 * mean n (fun k => |t k - b|) * η + η^2 := by
    change _ = mean n (fun k => (t k - b)^2) + _ + _
    simp only [mean, add_sq, sq_abs, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have avg := mean_abs_le hn (fun k => t k - b)
  change mean n (fun k => |t k - b|) ≤ Real.sqrt (variance n t) at avg
  rw [about_center hn, expand] at bound
  apply Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) hη, ?_⟩
  nlinarith [sq_nonneg (mean n s - b), Real.sq_sqrt (variance_nonneg n t),
    mul_le_mul_of_nonneg_right avg hη]

/-- A uniform error in the strides bounds the error in their population standard deviation. -/
theorem sqrt_variance_stable {n : ℕ} (hn : 0 < n) (s t : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (close : ∀ k < n, |s k - t k| ≤ η) :
    |Real.sqrt (variance n s) - Real.sqrt (variance n t)| ≤ η := by
  have a := deviation_le hn s t hη close
  have b := deviation_le hn t s hη (fun k hk => (abs_sub_comm _ _).trans_le (close k hk))
  rw [abs_le]
  constructor <;> linarith

/-- Both traces use the same carry at each tick. Each endpoint error lies in [0,width]
because the receiver uses the lower edge of its reported lifted cell. -/
theorem endpoint_cell_bound {n : ℕ} (hn : 0 < n) (reading lower : ℕ → ℝ) (carry : ℕ → ℕ)
    {width : ℝ} (hw : 0 ≤ width)
    (cells : ∀ k ≤ n, lower k ≤ reading k ∧ reading k ≤ lower k + width) :
    |Real.sqrt (variance n (fun k => reading (k+1) - reading k + carry k)) -
     Real.sqrt (variance n (fun k => lower (k+1) - lower k + carry k))| ≤ width := by
  apply sqrt_variance_stable hn _ _ hw
  intro k hk
  obtain ⟨lo, hi⟩ := cells k hk.le
  obtain ⟨lo', hi'⟩ := cells (k+1) hk
  rw [abs_le]
  constructor <;> linarith

/-- The receiver can compare its rational variance to the squared cell width. -/
theorem cells_certify_positive {n : ℕ} (hn : 0 < n) (reading lower : ℕ → ℝ) (carry : ℕ → ℕ)
    {width : ℝ} (hw : 0 ≤ width)
    (cells : ∀ k ≤ n, lower k ≤ reading k ∧ reading k ≤ lower k + width)
    (signal : width^2 < variance n (fun k => lower (k+1) - lower k + carry k)) :
    0 < variance n (fun k => reading (k+1) - reading k + carry k) := by
  by_contra! nonpos
  have zero := le_antisymm nonpos (variance_nonneg n _)
  have bound := endpoint_cell_bound hn reading lower carry hw cells
  rw [zero, Real.sqrt_zero, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at bound
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2
  rw [Real.sq_sqrt (variance_nonneg n _)] at sq
  exact (not_lt.mpr sq) signal

end Landfall.StrideVariance
