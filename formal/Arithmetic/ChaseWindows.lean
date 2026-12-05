import Arithmetic.CarryClock

/-! Copy comparisons between bounded marks committed on the multiplication walk. -/
namespace Landfall.ChaseWitnesses

open CarryClock

/-- Each endpoint can be chosen using the whole past. Assume only that it is
bounded and that the counted advance between these two endpoints is n copies
of the stored piece. Its discrepancy from the native advance is at most two. -/
theorem interval_drift {m ρ : ℝ} (hm : m ∈ Set.Ico 1 2) {q : ℕ → ℝ} (i n : ℕ)
    (start : q i ∈ Set.Icc 0 1) (finish : q (i + n) ∈ Set.Icc 0 1)
    (copies : q (i + n) - q i + ((turns m (i + n) : ℝ) - turns m i) = n * ρ) :
    |(n : ℝ) * (ρ - Real.logb 2 m)| ≤ 2 := by
  have a := log_mem (orbit_mem hm i)
  have b := log_mem (orbit_mem hm (i + n))
  rw [log_orbit hm] at a b
  rw [Nat.cast_add, add_mul] at b
  rw [abs_le, mul_sub]
  constructor <;> linarith [a.1, a.2, b.1, b.2, start.1, start.2, finish.1, finish.2]

/-- Arbitrarily long exact copy intervals force the rate. They may start
anywhere, with no scoring rule or fixed reading between their endpoints. -/
theorem long_windows_force_rate {m ρ : ℝ} (hm : m ∈ Set.Ico 1 2) {q : ℕ → ℝ}
    (bounded : ∀ n, q n ∈ Set.Icc 0 1)
    (windows : ∀ N : ℕ, ∃ i n : ℕ, N ≤ n ∧
      q (i + n) - q i + ((turns m (i + n) : ℝ) - turns m i) = n * ρ) :
    ρ = Real.logb 2 m := by
  by_contra wrong
  have pos : 0 < |ρ - Real.logb 2 m| := abs_pos.mpr (sub_ne_zero.mpr wrong)
  obtain ⟨N, big⟩ := exists_nat_gt (2 / |ρ - Real.logb 2 m|)
  obtain ⟨i, n, large, copies⟩ := windows N
  have limit := interval_drift hm i n (bounded i) (bounded (i + n)) copies
  rw [abs_mul, Nat.abs_cast] at limit
  have large' : (N : ℝ) ≤ n := by exact_mod_cast large
  exact (not_lt_of_ge limit) ((div_lt_iff₀ pos).mp (big.trans_le large'))

/-- If bounded marks committed from the root pass at *every* tick, even
adaptive choices give the native reading at every actual arrival. -/
theorem committed_arrivals {m ρ : ℝ} (hm : m ∈ Set.Ico 1 2) {q : ℕ → ℝ}
    (root : q 0 = 0) (bounded : ∀ n, q n ∈ Set.Icc 0 1)
    (tick : ∀ n, q (n + 1) - q n + carry m (orbit m n) = ρ) :
    ρ = Real.logb 2 m ∧ ∀ n, q n = Real.logb 2 (orbit m n) := by
  have total : ∀ n : ℕ, q n + turns m n = n * ρ := by
    intro n
    induction n with
    | zero => simp [root]
    | succ n ih =>
      rw [turns_succ, Nat.cast_add, Nat.cast_succ, add_mul, one_mul]
      linarith [tick n]
  have rate : ρ = Real.logb 2 m := by
    apply long_windows_force_rate hm bounded
    intro N
    exact ⟨0, N, le_rfl, by simpa [root] using total N⟩
  refine ⟨rate, fun n => ?_⟩
  rw [log_orbit hm, ← rate]
  linarith [total n]

end Landfall.ChaseWitnesses
