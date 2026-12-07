import Arithmetic.CarryClock

/-! Single-move checks on one multiplication walk. A committed reading passes a
checked move when its advance, with a halving counted as one turn, equals one
constant piece. Checks that start at positions dense in the binade force the
logarithm. Checks that leave an interval of starting positions unvisited admit
a strictly increasing rival that keeps the logarithm's own first piece. -/
namespace Landfall.DenseChecks

open CarryClock Finset

local notation "L" => Real.logb 2

/-- The moves in `N` start at positions that enter every interval of the binade. -/
def DenselyChecked (m : ℝ) (N : Set ℕ) : Prop :=
  ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 2 → ∃ n ∈ N, orbit m n ∈ Set.Ioo a b

/-- Every rooted monotone reading that pays its own first piece on each move
in `N` is the logarithm on the binade. -/
def Recognizes (m : ℝ) (N : Set ℕ) : Prop :=
  ∀ f : ℝ → ℝ, Rooted f → MonotoneOn f (Set.Ico 1 2) →
    (∀ n ∈ N, stride f m (orbit m n) = f m - f 1) → Set.EqOn f L (Set.Ico 1 2)

/-- Dense starting positions give starting phases in every interval of the turn. -/
private theorem phases {m : ℝ} {N : Set ℕ} (dense : DenselyChecked m N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ n ∈ N, L (orbit m n) ∈ Set.Ioo a b := by
  have two : (1 : ℝ) < 2 := by norm_num
  obtain ⟨n, hn, lo, hi⟩ := dense (2 ^ a) (2 ^ b) (Real.one_le_rpow two.le ha)
    (Real.rpow_lt_rpow_of_exponent_lt two hab)
    (by simpa using Real.rpow_le_rpow_of_exponent_le two.le hb)
  have pos : 0 < orbit m n := (Real.rpow_pos_of_pos (by norm_num) a).trans lo
  exact ⟨n, hn, (Real.lt_logb_iff_rpow_lt two pos).mpr lo,
    (Real.logb_lt_iff_lt_rpow two pos).mpr hi⟩

/-- In lifted time the checked moves start in every interval of the line. -/
private theorem checked_times {m : ℝ} (hm : m ∈ Set.Ico 1 2) {N : Set ℕ}
    (dense : DenselyChecked m N) (u : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ n ∈ N, ∃ z : ℤ, u < n * L m + z ∧ n * L m + z < u + ε := by
  obtain ⟨n, hn, lo, hi⟩ := phases dense (Int.fract_nonneg u)
    (lt_min (lt_add_of_pos_right _ pos) (Int.fract_lt_one u)) (min_le_right _ _)
  rw [log_orbit hm] at lo hi
  have hi' := hi.trans_le (min_le_left _ _)
  have split := Int.floor_add_fract u
  refine ⟨n, hn, ⌊u⌋ - turns m n, ?_, ?_⟩ <;> push_cast <;> linarith

/-- A dense set of checked moves exists only on a walk whose stride is irrational. -/
theorem irrational_of_dense {m : ℝ} (hm : m ∈ Set.Ico 1 2) {N : Set ℕ}
    (dense : DenselyChecked m N) : Irrational (L m) := by
  rintro ⟨r, hr⟩
  have den : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨n, -, lo, hi⟩ := phases dense (a := 0) (b := 1 / r.den) le_rfl (by positivity)
    (by rw [div_le_one den]; exact_mod_cast r.den_pos)
  rw [log_orbit hm, ← hr] at lo hi
  have whole : (r : ℝ) * r.den = r.num := by
    rw [Rat.cast_def]
    field_simp
  have cleared : ((n : ℝ) * r - turns m n) * r.den =
      (((n : ℤ) * r.num - (turns m n : ℤ) * (r.den : ℤ) : ℤ) : ℝ) := by
    push_cast
    linear_combination (n : ℝ) * whole
  have above : (0 : ℝ) < (((n : ℤ) * r.num - (turns m n : ℤ) * (r.den : ℤ) : ℤ) : ℝ) := by
    rw [← cleared]
    exact mul_pos lo den
  have below : (((n : ℤ) * r.num - (turns m n : ℤ) * (r.den : ℤ) : ℤ) : ℝ) < 1 := by
    rw [← cleared]
    calc ((n : ℝ) * r - turns m n) * r.den < 1 / r.den * r.den :=
          mul_lt_mul_of_pos_right hi den
      _ = 1 := by field_simp
  have a : (0 : ℤ) < (n : ℤ) * r.num - (turns m n : ℤ) * (r.den : ℤ) := by exact_mod_cast above
  have b : (n : ℤ) * r.num - (turns m n : ℤ) * (r.den : ℤ) < 1 := by exact_mod_cast below
  omega

section forcing

variable {m ρ : ℝ} {q : ℕ → ℝ} {N : Set ℕ}

/-- Marks lifted by the actual number of halvings keep the order of lifted
times, however many turns apart the two times lie. The marks may be chosen
during play. They are only required to respect the order of Eve's positions. -/
theorem lifted_le (hm : m ∈ Set.Ico 1 2) (bounded : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (ordered : ∀ a b, orbit m a ≤ orbit m b → q a ≤ q b) {a b : ℕ} {z : ℤ}
    (le : (a : ℝ) * L m ≤ b * L m + z) :
    q a + turns m a ≤ q b + turns m b + z := by
  have ha := orbit_mem hm a
  have hb := orbit_mem hm b
  have la := log_mem ha
  have lb := log_mem hb
  rw [log_orbit hm] at la lb
  rcases lt_or_ge ((turns m b : ℤ) + z) (turns m a + 1) with small | big
  · have real : (turns m a : ℝ) < turns m b + z + 1 := by linarith [la.1, lb.2]
    have int : (turns m a : ℤ) < turns m b + z + 1 := by exact_mod_cast real
    have same : (turns m b : ℤ) + z = turns m a := by omega
    have same' : (turns m b : ℝ) + z = turns m a := by exact_mod_cast same
    have order : L (orbit m a) ≤ L (orbit m b) := by
      rw [log_orbit hm, log_orbit hm]
      linarith
    have xle := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (zero_lt_one.trans_le ha.1)
      (zero_lt_one.trans_le hb.1)).mp order
    linarith [ordered a b xle]
  · have real : (turns m a : ℝ) + 1 ≤ turns m b + z := by exact_mod_cast big
    linarith [(bounded a).2, (bounded b).1]

/-- A bounded mark stays within one turn of the logarithm at every arrival. -/
private theorem lifted_near (hm : m ∈ Set.Ico 1 2) (bounded : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) : |q n + turns m n - n * L m| ≤ 1 := by
  have h := log_mem (orbit_mem hm n)
  rw [log_orbit hm] at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, (bounded n).1, (bounded n).2]

/-- A checked move adds one piece to the lifted mark. -/
private theorem checked_move (pass : ∀ n ∈ N, q (n + 1) - q n + carry m (orbit m n) = ρ)
    {b : ℕ} (hb : b ∈ N) : q (b + 1) + turns m (b + 1) = q b + turns m b + ρ := by
  have h := pass b hb
  rw [turns_succ]
  push_cast
  linarith

/-- Follow `k` moves of the walk from tick `a`, each time through a checked move
that starts just after the last one ended. The lifted mark gains at least `k` pieces. -/
theorem hops_after (hm : m ∈ Set.Ico 1 2) (bounded : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (ordered : ∀ a b, orbit m a ≤ orbit m b → q a ≤ q b) (dense : DenselyChecked m N)
    (pass : ∀ n ∈ N, q (n + 1) - q n + carry m (orbit m n) = ρ) (a k : ℕ) {ε : ℝ}
    (pos : 0 < ε) :
    ∃ b ∈ N, ∃ z : ℤ, ((a + k : ℕ) : ℝ) * L m < b * L m + z ∧
      b * L m + z < ((a + k : ℕ) : ℝ) * L m + ε ∧
      q a + turns m a + k * ρ ≤ q b + turns m b + z := by
  induction k generalizing ε with
  | zero =>
    obtain ⟨b, hb, z, lo, hi⟩ := checked_times hm dense (a * L m) pos
    refine ⟨b, hb, z, by simpa using lo, by simpa using hi, ?_⟩
    simpa using lifted_le hm bounded ordered lo.le
  | succ k ih =>
    obtain ⟨b, hb, z, lo, hi, gain⟩ := ih (half_pos pos)
    obtain ⟨c, hc, w, lo', hi'⟩ :=
      checked_times hm dense (((b + 1 : ℕ) : ℝ) * L m + z) (half_pos pos)
    have next := checked_move pass hb
    have order := lifted_le hm bounded ordered (a := b + 1) (b := c) (z := w - z)
      (by push_cast at lo' ⊢; linarith)
    push_cast at lo hi lo' hi' order ⊢
    exact ⟨c, hc, w, by linarith, by linarith, by linarith⟩

/-- The same journey through checked moves that start just before each arrival.
The lifted mark gains at most `k` pieces. -/
theorem hops_before (hm : m ∈ Set.Ico 1 2) (bounded : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (ordered : ∀ a b, orbit m a ≤ orbit m b → q a ≤ q b) (dense : DenselyChecked m N)
    (pass : ∀ n ∈ N, q (n + 1) - q n + carry m (orbit m n) = ρ) (a k : ℕ) {ε : ℝ}
    (pos : 0 < ε) :
    ∃ b ∈ N, ∃ z : ℤ, ((a + k : ℕ) : ℝ) * L m - ε < b * L m + z ∧
      b * L m + z < ((a + k : ℕ) : ℝ) * L m ∧
      q b + turns m b + z ≤ q a + turns m a + k * ρ := by
  induction k generalizing ε with
  | zero =>
    obtain ⟨b, hb, z, lo, hi⟩ := checked_times hm dense (a * L m - ε) pos
    have order := lifted_le hm bounded ordered (a := b) (b := a) (z := -z)
      (by push_cast; linarith)
    push_cast at order
    refine ⟨b, hb, z, by simpa using lo, by simpa using hi, ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ k ih =>
    obtain ⟨b, hb, z, lo, hi, loss⟩ := ih (half_pos pos)
    obtain ⟨c, hc, w, lo', hi'⟩ :=
      checked_times hm dense (((b + 1 : ℕ) : ℝ) * L m + z - ε / 2) (half_pos pos)
    have next := checked_move pass hb
    have order := lifted_le hm bounded ordered (a := c) (b := b + 1) (z := z - w)
      (by push_cast at hi' ⊢; linarith)
    push_cast at lo hi lo' hi' order ⊢
    exact ⟨c, hc, w, by linarith, by linarith, by linarith⟩

/-- Dense checks force the piece to be the logarithm of the factor. -/
theorem dense_checks_force_rate (hm : m ∈ Set.Ico 1 2) (root : q 0 = 0)
    (bounded : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (ordered : ∀ a b, orbit m a ≤ orbit m b → q a ≤ q b) (dense : DenselyChecked m N)
    (pass : ∀ n ∈ N, q (n + 1) - q n + carry m (orbit m n) = ρ) : ρ = L m := by
  have start : q 0 + turns m 0 = 0 := by simp [root]
  have close : ∀ k : ℕ, |k * (ρ / 2) - k * (L m / 2)| ≤ 1 := by
    intro k
    obtain ⟨b, -, z, -, hi, gain⟩ := hops_after hm bounded ordered dense pass 0 k one_pos
    obtain ⟨c, -, w, lo, -, loss⟩ := hops_before hm bounded ordered dense pass 0 k one_pos
    have nb := abs_le.mp (lifted_near hm bounded b)
    have nc := abs_le.mp (lifted_near hm bounded c)
    rw [start] at gain loss
    simp only [Nat.zero_add] at hi lo
    rw [abs_le]
    constructor <;> linarith [nb.1, nb.2, nc.1, nc.2]
  linarith [rate_unique close]

/-- Marks chosen during play, bounded, rooted and in the order of Eve's positions.
If every move in a dense set of checks pays one piece, the piece is the logarithm
of the factor and every mark is the logarithm of its position, checked or not. -/
theorem dense_checks_force_marks (hm : m ∈ Set.Ico 1 2) (root : q 0 = 0)
    (bounded : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (ordered : ∀ a b, orbit m a ≤ orbit m b → q a ≤ q b) (dense : DenselyChecked m N)
    (pass : ∀ n ∈ N, q (n + 1) - q n + carry m (orbit m n) = ρ) :
    ρ = L m ∧ ∀ n, q n = L (orbit m n) := by
  have rate := dense_checks_force_rate hm root bounded ordered dense pass
  have start : q 0 + turns m 0 = 0 := by simp [root]
  refine ⟨rate, fun a => ?_⟩
  rw [log_orbit hm]
  by_contra ne
  rcases lt_or_gt_of_ne ne with under | over
  · -- The mark is short by `η`. Arrive just after a whole number of turns, from below.
    obtain ⟨η, η0, hη⟩ : ∃ η : ℝ, 0 < η ∧ q a + turns m a = a * L m - η :=
      ⟨a * L m - turns m a - q a, by linarith, by ring⟩
    obtain ⟨b₀, -, z₀, lo₀, hi₀⟩ :=
      checked_times hm dense (-(a * L m) + η / 4) (show 0 < η / 4 by linarith)
    obtain ⟨b, -, z, lo, -, loss⟩ :=
      hops_before hm bounded ordered dense pass a b₀ (show 0 < η / 4 by linarith)
    push_cast at lo
    have order := lifted_le hm bounded ordered (a := 0) (b := b) (z := z + z₀)
      (by push_cast; linarith)
    rw [start] at order
    push_cast at order
    rw [rate] at loss
    linarith
  · -- The mark is long by `η`. Arrive just before a whole number of turns, from above.
    obtain ⟨η, η0, hη⟩ : ∃ η : ℝ, 0 < η ∧ q a + turns m a = a * L m + η :=
      ⟨q a - (a * L m - turns m a), by linarith, by ring⟩
    obtain ⟨b₀, -, z₀, lo₀, hi₀⟩ :=
      checked_times hm dense (-(a * L m) - η / 2) (show 0 < η / 4 by linarith)
    obtain ⟨b, -, z, -, hi, gain⟩ :=
      hops_after hm bounded ordered dense pass a b₀ (show 0 < η / 4 by linarith)
    push_cast at hi
    have order := lifted_le hm bounded ordered (a := b) (b := 0) (z := -(z + z₀))
      (by push_cast; linarith)
    rw [start] at order
    push_cast at order
    rw [rate] at gain
    linarith

end forcing

/-- Single-move checks that start at positions dense in the binade force the
piece and the whole committed reading. The checked moves need not be adjacent.
The reading is fixed even at positions the walk never visits. -/
theorem dense_checks_force_reading {f : ℝ → ℝ} {m ρ : ℝ} {N : Set ℕ} (hm : m ∈ Set.Ico 1 2)
    (rooted : Rooted f) (mono : MonotoneOn f (Set.Ico 1 2)) (dense : DenselyChecked m N)
    (pass : ∀ n ∈ N, stride f m (orbit m n) = ρ) :
    ρ = L m ∧ Set.EqOn f L (Set.Ico 1 2) := by
  have marks := dense_checks_force_marks hm (q := fun n => f (orbit m n)) rooted.1
    (fun n => rooted.2 _ (orbit_mem hm n))
    (fun a b le => mono (orbit_mem hm a) (orbit_mem hm b) le) dense pass
  exact ⟨marks.1, monotone_reading hm (irrational_of_dense hm dense) mono marks.2⟩

end Landfall.DenseChecks
