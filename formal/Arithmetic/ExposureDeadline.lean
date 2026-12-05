import Arithmetic.CarryClock

/-! Eve's walk by `a / b` settles each carry by comparing the integers `a ^ n`
and `2 ^ c * b ^ n`. Two different positive integers differ by at least one.
That alone keeps a rational figure `p / q` at least `1 / (q * (a ^ q + 1))` from
the logarithm of the factor, and the figure then fails at every tick after
`q * (a ^ q + 1)`. No estimate for linear forms in logarithms is used. -/
namespace Landfall.ExposureDeadline

open CarryClock

local notation "L" => Real.logb 2

/-- The factor `a / b` lies in the binade and above its lower end. -/
theorem factor_mem {a b : ℕ} (lo : b < a) (hi : a < 2 * b) :
    (a : ℝ) / b ∈ Set.Ico (1 : ℝ) 2 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have lo' : (b : ℝ) < a := by exact_mod_cast lo
  have hi' : (a : ℝ) < 2 * b := by exact_mod_cast hi
  constructor
  · rw [le_div_iff₀ hb]
    linarith
  · rw [div_lt_iff₀ hb]
    linarith

/-- No power of the factor is a power of two, so the two integers that decide a
carry never coincide. -/
theorem power_ne {a b : ℕ} (lo : b < a) (hi : a < 2 * b) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    a ^ q ≠ 2 ^ p * b ^ q := by
  intro eq
  have hb : 0 < b := by omega
  have bR : (0 : ℝ) < b := by exact_mod_cast hb
  have qR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : (1 : ℚ) < (a : ℚ) / b := by
    rw [lt_div_iff₀ (by exact_mod_cast hb)]
    exact_mod_cast (by omega : 1 * b < a)
  have h2 : (a : ℚ) / b < 2 := by
    rw [div_lt_iff₀ (by exact_mod_cast hb)]
    exact_mod_cast hi
  have pw : ((a : ℝ) / b) ^ q = 2 ^ p := by
    rw [div_pow, div_eq_iff (pow_pos bR q).ne']
    exact_mod_cast eq
  have h := congrArg L pw
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  refine rational_factor h1 h2 ⟨(p : ℚ) / q, ?_⟩
  push_cast
  rw [div_eq_iff qR]
  linarith

/-- Two positive reals at least one apart have natural logarithms at least
`1 / (x + 1)` apart. -/
theorem log_apart {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (apart : x + 1 ≤ y ∨ y + 1 ≤ x) :
    1 / (x + 1) ≤ |Real.log (y / x)| := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have x0 : x ≠ 0 := hx.ne'
  have y0 : y ≠ 0 := hy.ne'
  have x1 : x + 1 ≠ 0 := hx1.ne'
  rcases apart with h | h
  · have lower := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [inv_div] at lower
    have id : 1 - x / y - 1 / (x + 1) = x * (y - x - 1) / (y * (x + 1)) := by
      field_simp
      ring
    have nn : 0 ≤ x * (y - x - 1) / (y * (x + 1)) :=
      div_nonneg (mul_nonneg hx.le (by linarith)) (mul_pos hy hx1).le
    have this : 1 / (x + 1) ≤ Real.log (y / x) := by linarith
    rw [abs_of_nonneg ((one_div_pos.mpr hx1).le.trans this)]
    exact this
  · have lower := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [inv_div] at lower
    have flip : Real.log (y / x) = -Real.log (x / y) := by
      rw [← Real.log_inv, inv_div]
    have id : 1 - y / x - 1 / (x + 1) = (x * (x - y - 1) + (x - y)) / (x * (x + 1)) := by
      field_simp
      ring
    have nn : 0 ≤ (x * (x - y - 1) + (x - y)) / (x * (x + 1)) :=
      div_nonneg (add_nonneg (mul_nonneg hx.le (by linarith)) (by linarith))
        (mul_pos hx hx1).le
    have this : 1 / (x + 1) ≤ Real.log (x / y) := by linarith
    rw [flip, abs_neg, abs_of_nonneg ((one_div_pos.mpr hx1).le.trans this)]
    exact this

/-- The integers `a ^ q` and `2 ^ p * b ^ q` differ by at least one. That keeps
`p` at least `1 / (a ^ q + 1)` from `q` copies of the logarithm of the factor. -/
theorem log_gap {a b : ℕ} (lo : b < a) (hi : a < 2 * b) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    1 / ((a : ℝ) ^ q + 1) ≤ |(p : ℝ) - q * L ((a : ℝ) / b)| := by
  have bR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have aR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have x0 : (0 : ℝ) < (a : ℝ) ^ q := pow_pos aR q
  have two : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have bq : (0 : ℝ) < (b : ℝ) ^ q := pow_pos bR q
  have y0 : (0 : ℝ) < (2 : ℝ) ^ p * (b : ℝ) ^ q := mul_pos two bq
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2ne : Real.log 2 ≠ 0 := l2.ne'
  have l2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have key : (p : ℝ) - q * L ((a : ℝ) / b)
      = Real.log ((2 : ℝ) ^ p * (b : ℝ) ^ q / (a : ℝ) ^ q) / Real.log 2 := by
    rw [Real.log_div y0.ne' x0.ne', Real.log_mul two.ne' bq.ne', Real.log_pow, Real.log_pow,
      Real.log_pow, ← Real.log_div_log, Real.log_div aR.ne' bR.ne']
    field_simp
    ring
  have apart : (a : ℝ) ^ q + 1 ≤ (2 : ℝ) ^ p * (b : ℝ) ^ q ∨
      (2 : ℝ) ^ p * (b : ℝ) ^ q + 1 ≤ (a : ℝ) ^ q := by
    rcases Nat.lt_or_gt_of_ne (power_ne lo hi p hq) with h | h
    · left
      exact_mod_cast Nat.succ_le_of_lt h
    · right
      exact_mod_cast Nat.succ_le_of_lt h
  have gap := log_apart x0 y0 apart
  have nn : (0 : ℝ) ≤ 1 / ((a : ℝ) ^ q + 1) := by positivity
  rw [key, abs_div, abs_of_pos l2, le_div_iff₀ l2]
  linarith [mul_le_mul_of_nonneg_left l2' nn]

/-- A figure `p / q` is at least `1 / (q * (a ^ q + 1))` from the logarithm of
the factor. -/
theorem figure_gap {a b : ℕ} (lo : b < a) (hi : a < 2 * b) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    1 / ((q : ℝ) * ((a : ℝ) ^ q + 1)) ≤ |(p : ℝ) / q - L ((a : ℝ) / b)| := by
  have qR : (0 : ℝ) < q := by exact_mod_cast hq
  have q0 : (q : ℝ) ≠ 0 := qR.ne'
  have x1 : (a : ℝ) ^ q + 1 ≠ 0 := by positivity
  have h := log_gap lo hi p hq
  have id : (p : ℝ) / q - L ((a : ℝ) / b) = ((p : ℝ) - q * L ((a : ℝ) / b)) / q := by
    field_simp
  rw [id, abs_div, abs_of_pos qR, le_div_iff₀ qR]
  calc 1 / ((q : ℝ) * ((a : ℝ) ^ q + 1)) * q = 1 / ((a : ℝ) ^ q + 1) := by field_simp
    _ ≤ _ := h

/-- After tick `q * (a ^ q + 1)` the figure `p / q` leaves Eve's turn at every
tick. The bound is computed from the factor and the denominator alone. -/
theorem figure_deadline {a b : ℕ} (lo : b < a) (hi : a < 2 * b) (p : ℕ) {q : ℕ} (hq : 0 < q)
    {n : ℕ} (late : q * (a ^ q + 1) < n) :
    ¬ ((n : ℝ) * ((p : ℝ) / q) - turns ((a : ℝ) / b) n ∈ Set.Icc (0 : ℝ) 1) := by
  intro pass
  have hm := factor_mem lo hi
  have qR : (0 : ℝ) < q := by exact_mod_cast hq
  have x1 : (0 : ℝ) < (a : ℝ) ^ q + 1 := by positivity
  have dpos : 0 < (q : ℝ) * ((a : ℝ) ^ q + 1) := mul_pos qR x1
  have gap := figure_gap lo hi p hq
  have below := Int.floor_le ((n : ℝ) * L ((a : ℝ) / b))
  have above := Int.lt_floor_add_one ((n : ℝ) * L ((a : ℝ) / b))
  rw [turns_floor hm n] at below above
  push_cast at below above
  have close : |(n : ℝ) * ((p : ℝ) / q - L ((a : ℝ) / b))| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [pass.1, pass.2]
  have nR : (q : ℝ) * ((a : ℝ) ^ q + 1) < n := by exact_mod_cast late
  have big : 1 < (n : ℝ) * |(p : ℝ) / q - L ((a : ℝ) / b)| := by
    calc (1 : ℝ) = (q * ((a : ℝ) ^ q + 1)) * (1 / (q * ((a : ℝ) ^ q + 1))) := by
          field_simp
      _ < n * (1 / (q * ((a : ℝ) ^ q + 1))) :=
          mul_lt_mul_of_pos_right nR (one_div_pos.mpr dpos)
      _ ≤ n * |(p : ℝ) / q - L ((a : ℝ) / b)| :=
          mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg n)
  rw [abs_mul, Nat.abs_cast] at close
  linarith

/-- A figure with denominator `q` that still passes at tick `n` has
`n ≤ q * (a ^ q + 1)`. -/
theorem passing_tick_le {a b : ℕ} (lo : b < a) (hi : a < 2 * b) (p : ℕ) {q : ℕ} (hq : 0 < q)
    {n : ℕ} (pass : (n : ℝ) * ((p : ℝ) / q) - turns ((a : ℝ) / b) n ∈ Set.Icc (0 : ℝ) 1) :
    n ≤ q * (a ^ q + 1) := by
  by_contra late
  exact figure_deadline lo hi p hq (not_le.mp late) pass

end Landfall.ExposureDeadline
