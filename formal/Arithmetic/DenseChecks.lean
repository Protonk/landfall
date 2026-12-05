import Arithmetic.ConsecutiveCopies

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

/-- Starting phases in every interval of the turn give dense starting positions. -/
private theorem of_phases {m : ℝ} (hm : m ∈ Set.Ico 1 2) {N : Set ℕ}
    (phase : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ n ∈ N, L (orbit m n) ∈ Set.Ioo a b) :
    DenselyChecked m N := by
  intro a b ha hab hb
  have two : (1 : ℝ) < 2 := by norm_num
  have apos : 0 < a := zero_lt_one.trans_le ha
  have bpos : 0 < b := apos.trans hab
  obtain ⟨n, hn, lo, hi⟩ := phase (L a) (L b) (Real.logb_nonneg two ha)
    ((Real.logb_lt_logb_iff two apos bpos).mpr hab)
    (by simpa using (Real.logb_le_logb two bpos (by norm_num : (0 : ℝ) < 2)).mpr hb)
  have pos : 0 < orbit m n := zero_lt_one.trans_le (orbit_mem hm n).1
  exact ⟨n, hn, (Real.logb_lt_logb_iff two apos pos).mp lo,
    (Real.logb_lt_logb_iff two pos bpos).mp hi⟩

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

/-- Sampled every `d` moves, the walk enters a given interval of phases within a
bounded number of samples from every tick. -/
private theorem spaced_visits {m : ℝ} (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m)) {d : ℕ}
    (hd : d ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ M : ℕ, ∀ i : ℕ, ∃ j ≤ M, L (orbit m (i + d * j)) ∈ Set.Ioo a b := by
  have opn : IsOpen ((↑) '' Set.Ioo a b : Set (AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨M, visit⟩ := ConsecutiveCopies.uniform_rotation_visit (irr.natCast_mul hd) opn
    ((Set.nonempty_Ioo.mpr hab).image _)
  refine ⟨M, fun i => ?_⟩
  obtain ⟨j, hj, z, hz, eq⟩ := visit (i • (L m : AddCircle (1 : ℝ)))
  have spaced : j • (((d : ℝ) * L m : ℝ) : AddCircle (1 : ℝ)) =
      (d * j) • (L m : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have phase : (z : AddCircle (1 : ℝ)) = (L (orbit m (i + d * j)) : AddCircle (1 : ℝ)) := by
    rw [eq, spaced, orbit_phase hm, add_nsmul]
  have zmem : z ∈ Set.Ico 0 (0 + (1 : ℝ)) :=
    ⟨ha.trans hz.1.le, by simpa using hz.2.trans_le hb⟩
  have pmem : L (orbit m (i + d * j)) ∈ Set.Ico 0 (0 + (1 : ℝ)) := by
    simpa using log_mem (orbit_mem hm (i + d * j))
  have same := (AddCircle.coe_eq_coe_iff_of_mem_Ico zmem pmem).mp phase
  exact ⟨j, hj, same ▸ hz⟩

/-- Arbitrarily long stretches of checks, each `d` moves after the last, start
in every interval. The stretches may begin anywhere. -/
theorem spaced_runs_dense {m : ℝ} (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m)) {N : Set ℕ}
    {d : ℕ} (hd : d ≠ 0) (runs : ∀ len : ℕ, ∃ i : ℕ, ∀ j < len, i + d * j ∈ N) :
    DenselyChecked m N := by
  apply of_phases hm
  intro a b ha hab hb
  obtain ⟨M, visit⟩ := spaced_visits hm irr hd ha hab hb
  obtain ⟨i, run⟩ := runs (M + 1)
  obtain ⟨j, hj, mem⟩ := visit i
  exact ⟨i + d * j, run j (by omega), mem⟩

/-- Arbitrarily long stretches of passing moves spaced `d` apart force the piece
and the reading. With `d = 1` these are runs of consecutive moves, on any walk
whose stride is irrational. With `d = 2` no two of the moves are adjacent. -/
theorem spaced_runs_force_reading {f : ℝ → ℝ} {m ρ : ℝ} (hm : m ∈ Set.Ico 1 2)
    (irr : Irrational (L m)) (rooted : Rooted f) (mono : MonotoneOn f (Set.Ico 1 2))
    {d : ℕ} (hd : d ≠ 0)
    (runs : ∀ len : ℕ, ∃ i : ℕ, ∀ j < len, stride f m (orbit m (i + d * j)) = ρ) :
    ρ = L m ∧ Set.EqOn f L (Set.Ico 1 2) :=
  dense_checks_force_reading hm rooted mono
    (spaced_runs_dense hm irr hd (N := {n | stride f m (orbit m n) = ρ}) runs) fun _ h => h

/-- Checking every other move from the root forces the piece and the reading. -/
theorem alternate_checks_force_reading {f : ℝ → ℝ} {m ρ : ℝ} (hm : m ∈ Set.Ico 1 2)
    (irr : Irrational (L m)) (rooted : Rooted f) (mono : MonotoneOn f (Set.Ico 1 2))
    (pass : ∀ k : ℕ, stride f m (orbit m (2 * k)) = ρ) :
    ρ = L m ∧ Set.EqOn f L (Set.Ico 1 2) :=
  spaced_runs_force_reading hm irr rooted mono two_ne_zero
    fun _ => ⟨0, fun j _ => by simpa using pass j⟩

/-! What a reading other than the logarithm must fail. -/

/-- A rooted monotone reading other than the logarithm fails every move that
starts in some interval, whatever piece the moves are tested against. -/
theorem wrong_reading_fails_on_interval {f : ℝ → ℝ} {m : ℝ} (hm : m ∈ Set.Ico 1 2)
    (rooted : Rooted f) (mono : MonotoneOn f (Set.Ico 1 2))
    (differs : ¬ Set.EqOn f L (Set.Ico 1 2)) (ρ : ℝ) :
    ∃ a b : ℝ, 1 ≤ a ∧ a < b ∧ b ≤ 2 ∧
      ∀ n : ℕ, orbit m n ∈ Set.Ioo a b → stride f m (orbit m n) ≠ ρ := by
  by_contra none
  push Not at none
  have dense : DenselyChecked m {n | stride f m (orbit m n) = ρ} := by
    intro a b ha hab hb
    obtain ⟨n, inside, pass⟩ := none a b ha hab hb
    exact ⟨n, pass, inside⟩
  exact differs (dense_checks_force_reading hm rooted mono dense fun _ h => h).2

/-- On a walk whose stride is irrational, such a reading fails at least once in
every window of `M + 1` consecutive moves. The bound depends on the reading. -/
theorem wrong_reading_fails_in_every_window {f : ℝ → ℝ} {m : ℝ} (hm : m ∈ Set.Ico 1 2)
    (irr : Irrational (L m)) (rooted : Rooted f) (mono : MonotoneOn f (Set.Ico 1 2))
    (differs : ¬ Set.EqOn f L (Set.Ico 1 2)) (ρ : ℝ) :
    ∃ M : ℕ, ∀ i : ℕ, ∃ j ≤ M, stride f m (orbit m (i + j)) ≠ ρ := by
  obtain ⟨a, b, ha, hab, hb, fails⟩ :=
    wrong_reading_fails_on_interval hm rooted mono differs ρ
  have two : (1 : ℝ) < 2 := by norm_num
  have apos : 0 < a := zero_lt_one.trans_le ha
  have bpos : 0 < b := apos.trans hab
  obtain ⟨M, visit⟩ := spaced_visits hm irr one_ne_zero (Real.logb_nonneg two ha)
    ((Real.logb_lt_logb_iff two apos bpos).mpr hab)
    (by simpa using (Real.logb_le_logb two bpos (by norm_num : (0 : ℝ) < 2)).mpr hb)
  refine ⟨M, fun i => ?_⟩
  obtain ⟨j, hj, lo, hi⟩ := visit i
  rw [one_mul] at lo hi
  have pos : 0 < orbit m (i + j) := zero_lt_one.trans_le (orbit_mem hm (i + j)).1
  exact ⟨j, hj, fails _ ⟨(Real.logb_lt_logb_iff two apos pos).mp lo,
    (Real.logb_lt_logb_iff two pos bpos).mp hi⟩⟩

/-! A rival for checks that leave an interval of starting positions unvisited. -/

/-- One tent in every turn of lifted time: height `κ * r` at phase `c` and zero
at phases further than `r` from `c`. -/
noncomputable def tent (κ c r t : ℝ) : ℝ := κ * max 0 (r - |Int.fract t - c|)

private theorem tent_sub_natCast (κ c r t : ℝ) (n : ℕ) : tent κ c r (t - n) = tent κ c r t := by
  rw [tent, tent, Int.fract_sub_natCast]

/-- A tent vanishes at a time whose every whole-turn translate is far from its peak. -/
private theorem tent_eq_zero {κ c r t : ℝ} (far : ∀ z : ℤ, r ≤ |t - z - c|) : tent κ c r t = 0 := by
  have h := far ⌊t⌋
  rw [Int.self_sub_floor] at h
  rw [tent, max_eq_left (by linarith), mul_zero]

/-- A tent falls no faster than `κ` per unit of lifted time, across turns as well. -/
private theorem tent_drop {κ c r : ℝ} (κ0 : 0 ≤ κ) (top : c + r ≤ 1) {s t : ℝ} (le : s ≤ t) :
    tent κ c r s - tent κ c r t ≤ κ * (t - s) := by
  have core : max 0 (r - |Int.fract s - c|) - max 0 (r - |Int.fract t - c|) ≤ t - s := by
    rcases eq_or_lt_of_le (Int.floor_mono le) with same | jump
    · have diff : Int.fract t - Int.fract s = t - s := by
        rw [← Int.self_sub_floor, ← Int.self_sub_floor, same]
        ring
      rcases le_total (r - |Int.fract s - c|) 0 with low | high
      · rw [max_eq_left low]
        linarith [le_max_left 0 (r - |Int.fract t - c|)]
      · rw [max_eq_right high]
        have tri := abs_sub_abs_le_abs_sub (Int.fract t - c) (Int.fract s - c)
        have eq : Int.fract t - c - (Int.fract s - c) = t - s := by linarith
        rw [eq, abs_of_nonneg (sub_nonneg.mpr le)] at tri
        linarith [le_max_right 0 (r - |Int.fract t - c|)]
    · have next : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast jump
      have fs := Int.self_sub_floor s
      have ft := Int.floor_le t
      have cap : max 0 (r - |Int.fract s - c|) ≤ 1 - Int.fract s :=
        max_le (by linarith [Int.fract_lt_one s]) (by linarith [le_abs_self (Int.fract s - c)])
      linarith [le_max_left 0 (r - |Int.fract t - c|)]
  calc tent κ c r s - tent κ c r t
      = κ * (max 0 (r - |Int.fract s - c|) - max 0 (r - |Int.fract t - c|)) := by
        rw [tent, tent]
        ring
    _ ≤ κ * (t - s) := mul_le_mul_of_nonneg_left core κ0

/-- `k` tents. The `j`-th stands `j + 1` strides after the first position of the tent. -/
noncomputable def tents (κ c r θ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range k, tent κ c r (t - (j + 1) * θ)

private theorem tents_sub_natCast (κ c r θ : ℝ) (k : ℕ) (t : ℝ) (n : ℕ) :
    tents κ c r θ k (t - n) = tents κ c r θ k t := by
  unfold tents
  refine sum_congr rfl fun j _ => ?_
  rw [show t - n - ((j : ℝ) + 1) * θ = t - ((j : ℝ) + 1) * θ - n by ring, tent_sub_natCast]

/-- One stride forward gains the tent at the start and loses the one `k` strides back. -/
private theorem tents_stride (κ c r θ : ℝ) (k : ℕ) (t : ℝ) :
    tents κ c r θ k (t + θ) - tents κ c r θ k t = tent κ c r t - tent κ c r (t - k * θ) := by
  have h := sum_range_sub' (fun j : ℕ => tent κ c r (t - j * θ)) k
  simp only [Nat.cast_zero, zero_mul, sub_zero] at h
  rw [← h]
  unfold tents
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show t + θ - ((j : ℝ) + 1) * θ = t - j * θ by ring, Nat.cast_succ]

private theorem tents_drop {κ c r : ℝ} (κ0 : 0 ≤ κ) (top : c + r ≤ 1) (θ : ℝ) (k : ℕ) {s t : ℝ}
    (le : s ≤ t) : tents κ c r θ k s - tents κ c r θ k t ≤ k * (κ * (t - s)) := by
  unfold tents
  rw [← sum_sub_distrib]
  calc ∑ j ∈ range k, (tent κ c r (s - ((j : ℝ) + 1) * θ) - tent κ c r (t - ((j : ℝ) + 1) * θ))
      ≤ ∑ _j ∈ range k, κ * (t - s) := sum_le_sum fun j _ => by
        have h := tent_drop κ0 top (s := s - ((j : ℝ) + 1) * θ) (t := t - ((j : ℝ) + 1) * θ)
          (by linarith)
        linarith
    _ = k * (κ * (t - s)) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The logarithm with `k` tents added along one orbit of the stride, rooted at one. -/
noncomputable def tentedLog (κ c r θ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  L x + tents κ c r θ k (L x) - tents κ c r θ k 0

/-- The tented logarithm pays the stride, plus the tent where the move starts,
less the tent `k` strides before the start. -/
theorem tentedLog_stride {m : ℝ} (hm : m ∈ Set.Ico 1 2) (κ c r : ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico 1 2) :
    stride (tentedLog κ c r (L m) k) m x =
      L m + tent κ c r (L x) - tent κ c r (L x - k * L m) := by
  have native := log_stride hm hx
  unfold stride at native ⊢
  have shift : L (step m x) = L x + L m - carry m x := by linarith
  have moved := tents_stride κ c r (L m) k (L x)
  simp only [tentedLog]
  rw [shift, tents_sub_natCast]
  linarith

/-- A phase outside `(α, β)` is at least `r` from every whole-turn translate of a
peak whose tent lies inside `(α, β)`. -/
private theorem far_of_outside {α β c r s : ℝ} (α0 : 0 ≤ α) (β1 : β ≤ 1) (lo : α ≤ c - r)
    (hi : c + r ≤ β) (hs : s ∈ Set.Ico (0 : ℝ) 1) (out : s ∉ Set.Ioo α β) (z : ℤ) :
    r ≤ |s - z - c| := by
  rcases lt_trichotomy z 0 with neg | rfl | pos
  · have : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    linarith [le_abs_self (s - z - c), hs.1]
  · rw [Int.cast_zero, sub_zero]
    by_cases below : s ≤ α
    · linarith [neg_abs_le (s - c)]
    · have above : β ≤ s := by
        by_contra h
        exact out ⟨lt_of_not_ge below, lt_of_not_ge h⟩
      linarith [le_abs_self (s - c)]
  · have : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    linarith [neg_abs_le (s - z - c), hs.2]

/-- Leave one interval of starting positions unchecked on a walk whose stride is
irrational. Some strictly increasing rooted reading other than the logarithm keeps
the logarithm's first piece and pays it on every move that starts outside the interval. -/
theorem gap_admits_rival {m : ℝ} (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m)) {a b : ℝ}
    (ha : 1 < a) (hab : a < b) (hb : b < 2) :
    ∃ f : ℝ → ℝ, Rooted f ∧ StrictMonoOn f (Set.Ico 1 2) ∧ f m - f 1 = L m ∧
      (∀ x ∈ Set.Ico 1 2, x ∉ Set.Ioo a b → stride f m x = L m) ∧
      ¬ Set.EqOn f L (Set.Ico 1 2) := by
  have two : (1 : ℝ) < 2 := by norm_num
  have apos : (0 : ℝ) < a := by linarith
  have bpos : (0 : ℝ) < b := by linarith
  have α0 : 0 < L a := Real.logb_pos two ha
  have αβ : L a < L b := (Real.logb_lt_logb_iff two apos bpos).mpr hab
  have β1 : L b < 1 := (log_mem (show b ∈ Set.Ico 1 2 from ⟨by linarith, hb⟩)).2
  -- Some arrival of the walk lies within a quarter of the interval's width after the root.
  obtain ⟨k, wlo, whi⟩ := dense_orbit hm irr (a := 0) (b := (L b - L a) / 4) le_rfl
    (by linarith) (by linarith)
  have k0 : k ≠ 0 := by
    rintro rfl
    simp at wlo
  have kpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero k0
  obtain ⟨w, w0, w4, wk⟩ :
      ∃ w : ℝ, 0 < w ∧ w < (L b - L a) / 4 ∧ (k : ℝ) * L m = w + turns m k :=
    ⟨L (orbit m k), wlo, whi, by rw [log_orbit hm]; ring⟩
  have κ0 : (0 : ℝ) < 1 / (2 * k) := by positivity
  have half : (k : ℝ) * (1 / (2 * k)) = 1 / 2 := by field_simp
  have top : L a + w + w / 2 ≤ 1 := by linarith
  -- The tent at `L a + w` and its copy `k` strides later both lie inside the interval.
  have here : ∀ s ∈ Set.Ico (0 : ℝ) 1, s ∉ Set.Ioo (L a) (L b) →
      tent (1 / (2 * k)) (L a + w) (w / 2) s = 0 := fun s hs out =>
    tent_eq_zero (far_of_outside α0.le β1.le (by linarith) (by linarith) hs out)
  have back : ∀ s ∈ Set.Ico (0 : ℝ) 1, s ∉ Set.Ioo (L a) (L b) →
      tent (1 / (2 * k)) (L a + w) (w / 2) (s - k * L m) = 0 := fun s hs out =>
    tent_eq_zero fun z => by
      have h := far_of_outside (c := L a + w + w) (r := w / 2) α0.le β1.le (by linarith)
        (by linarith) hs out (turns m k + z)
      have e : s - k * L m - z - (L a + w) =
          s - ((turns m k + z : ℤ) : ℝ) - (L a + w + w) := by
        push_cast
        linarith
      rwa [e]
  have drop : ∀ {s t : ℝ}, s ≤ t →
      tents (1 / (2 * k)) (L a + w) (w / 2) (L m) k s -
        tents (1 / (2 * k)) (L a + w) (w / 2) (L m) k t ≤ (t - s) / 2 := fun {s t} le =>
    calc _ ≤ (k : ℝ) * (1 / (2 * k) * (t - s)) := tents_drop κ0.le top (L m) k le
      _ = (t - s) / 2 := by rw [← mul_assoc, half]; ring
  set f := tentedLog (1 / (2 * k)) (L a + w) (w / 2) (L m) k with hf
  have pays : ∀ x ∈ Set.Ico (1 : ℝ) 2, x ∉ Set.Ioo a b → stride f m x = L m := by
    intro x hx out
    have xpos : 0 < x := zero_lt_one.trans_le hx.1
    have outside : L x ∉ Set.Ioo (L a) (L b) := fun h => out
      ⟨(Real.logb_lt_logb_iff two apos xpos).mp h.1, (Real.logb_lt_logb_iff two xpos bpos).mp h.2⟩
    rw [hf, tentedLog_stride hm _ _ _ k hx, here _ (log_mem hx) outside,
      back _ (log_mem hx) outside]
    ring
  have increasing : StrictMonoOn f (Set.Ico 1 2) := by
    intro x hx y hy lt
    have order : L x < L y := (Real.logb_lt_logb_iff two (zero_lt_one.trans_le hx.1)
      (zero_lt_one.trans_le hy.1)).mpr lt
    have h := drop order.le
    simp only [hf, tentedLog]
    linarith
  have root : f 1 = 0 := by simp [hf, tentedLog]
  refine ⟨f, ⟨root, fun x hx => ⟨?_, ?_⟩⟩, increasing, ?_, pays, ?_⟩
  · rcases hx.1.eq_or_lt with rfl | above
    · exact root.ge
    · exact root ▸ (increasing (by norm_num) hx above).le
  · have lx := log_mem hx
    have h := drop lx.2.le
    have wrap := tents_sub_natCast (1 / (2 * k)) (L a + w) (w / 2) (L m) k 1 1
    simp only [Nat.cast_one, sub_self] at wrap
    simp only [hf, tentedLog]
    linarith [lx.2]
  · have h := pays 1 (by norm_num) fun inside => by linarith [inside.1]
    have first : stride f m 1 = f m - f 1 := by simp [stride, step, carry, hm.2]
    rw [← first, h]
  · intro eq
    have c0 : 0 ≤ L a + w := by linarith
    have c1 : L a + w < 1 := by linarith
    have xmem : (2 : ℝ) ^ (L a + w) ∈ Set.Ico (1 : ℝ) 2 :=
      ⟨Real.one_le_rpow two.le c0, by simpa using Real.rpow_lt_rpow_of_exponent_lt two c1⟩
    have lx : L ((2 : ℝ) ^ (L a + w)) = L a + w := Real.logb_rpow (by norm_num) (by norm_num)
    have same : stride f m ((2 : ℝ) ^ (L a + w)) = L m := by
      rw [← log_stride hm xmem]
      unfold stride
      rw [eq (step_mem hm xmem), eq xmem]
    rw [hf, tentedLog_stride hm _ _ _ k xmem, lx] at same
    have peak : tent (1 / (2 * k)) (L a + w) (w / 2) (L a + w) = 1 / (2 * k) * (w / 2) := by
      rw [tent, Int.fract_eq_self.mpr ⟨c0, c1⟩, sub_self, abs_zero, sub_zero,
        max_eq_right (by linarith)]
    have gone : tent (1 / (2 * k)) (L a + w) (w / 2) (L a + w - k * L m) = 0 :=
      tent_eq_zero fun z => by
        have e : L a + w - k * L m - z - (L a + w) = -(w + ((turns m k + z : ℤ) : ℝ)) := by
          push_cast
          linarith
        rw [e, abs_neg]
        rcases le_or_gt 0 (turns m k + z : ℤ) with nonneg | neg
        · have : (0 : ℝ) ≤ ((turns m k + z : ℤ) : ℝ) := by exact_mod_cast nonneg
          linarith [le_abs_self (w + ((turns m k + z : ℤ) : ℝ))]
        · have : ((turns m k + z : ℤ) : ℝ) ≤ -1 := by
            exact_mod_cast (by omega : (turns m k + z : ℤ) ≤ -1)
          linarith [neg_abs_le (w + ((turns m k + z : ℤ) : ℝ))]
    rw [peak, gone] at same
    have height : (0 : ℝ) < 1 / (2 * k) * (w / 2) := by positivity
    linarith

/-- A schedule of single-move checks recognizes the logarithm exactly when the
checked moves start at positions dense in the binade. -/
theorem recognizes_iff_dense {m : ℝ} (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m))
    (N : Set ℕ) : Recognizes m N ↔ DenselyChecked m N := by
  constructor
  · intro recognizes
    by_contra sparse
    unfold DenselyChecked at sparse
    push Not at sparse
    obtain ⟨a, b, ha, hab, hb, miss⟩ := sparse
    obtain ⟨f, rooted, strict, piece, pays, differs⟩ := gap_admits_rival hm irr
      (a := a + (b - a) / 3) (b := b - (b - a) / 3) (by linarith) (by linarith) (by linarith)
    apply differs
    apply recognizes f rooted strict.monotoneOn
    intro n hn
    rw [piece]
    exact pays _ (orbit_mem hm n) fun inside =>
      miss n hn ⟨by linarith [inside.1], by linarith [inside.2]⟩
  · intro dense f rooted mono pass
    exact (dense_checks_force_reading hm rooted mono dense pass).2

/-! No fixed length of passing runs is enough. -/

/-- The first `len` multiples of an irrational stride stay a fixed distance from
every whole number of turns. -/
private theorem multiples_apart {θ : ℝ} (irr : Irrational θ) (len : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → k ≤ len → ∀ z : ℤ, δ ≤ |k * θ - z| := by
  induction len with
  | zero => exact ⟨1, one_pos, fun k h1 h0 => absurd h1 (by omega)⟩
  | succ len ih =>
    obtain ⟨δ, pos, far⟩ := ih
    have next : Irrational (((len + 1 : ℕ) : ℝ) * θ) := irr.natCast_mul (Nat.succ_ne_zero len)
    have gap : 0 < |((len + 1 : ℕ) : ℝ) * θ - round (((len + 1 : ℕ) : ℝ) * θ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (next.ne_int _))
    refine ⟨min δ _, lt_min pos gap, fun k h1 hk z => ?_⟩
    rcases Nat.lt_or_ge k (len + 1) with small | big
    · exact (min_le_left _ _).trans (far k h1 (by omega) z)
    · obtain rfl : k = len + 1 := by omega
      exact (min_le_right _ _).trans (round_le _ z)

/-- For every `len` a strictly increasing rival with the logarithm's own first
piece passes each of the `len` moves that follow a move it fails. Runs of any
bounded length therefore leave a rival, on every walk whose stride is irrational. -/
theorem bounded_runs_admit_rival {m : ℝ} (hm : m ∈ Set.Ico 1 2) (irr : Irrational (L m))
    (len : ℕ) :
    ∃ f : ℝ → ℝ, Rooted f ∧ StrictMonoOn f (Set.Ico 1 2) ∧ f m - f 1 = L m ∧
      ¬ Set.EqOn f L (Set.Ico 1 2) ∧
      ∀ n : ℕ, stride f m (orbit m n) ≠ L m →
        ∀ k : ℕ, 1 ≤ k → k ≤ len → stride f m (orbit m (n + k)) = L m := by
  have two : (1 : ℝ) < 2 := by norm_num
  obtain ⟨δ, pos, far⟩ := multiples_apart irr len
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = min δ 1 / 2 := ⟨_, rfl⟩
  have small := lt_min pos one_pos
  have w0 : 0 < w := by linarith
  have wδ : w < δ := by linarith [min_le_left δ 1]
  have w1 : w ≤ 1 / 2 := by linarith [min_le_right δ 1]
  have apos : (0 : ℝ) < 2 ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have bpos : (0 : ℝ) < 2 ^ (1 / 4 + w) := Real.rpow_pos_of_pos (by norm_num) _
  have la : L ((2 : ℝ) ^ (1 / 4 : ℝ)) = 1 / 4 := Real.logb_rpow (by norm_num) (by norm_num)
  have lb : L ((2 : ℝ) ^ (1 / 4 + w)) = 1 / 4 + w := Real.logb_rpow (by norm_num) (by norm_num)
  obtain ⟨f, rooted, strict, piece, pays, differs⟩ := gap_admits_rival hm irr
    (a := (2 : ℝ) ^ (1 / 4 : ℝ)) (b := (2 : ℝ) ^ (1 / 4 + w))
    (Real.one_lt_rpow two (by norm_num))
    (Real.rpow_lt_rpow_of_exponent_lt two (by linarith))
    (by simpa using Real.rpow_lt_rpow_of_exponent_lt two (show 1 / 4 + w < 1 by linarith))
  have inside : ∀ n : ℕ, stride f m (orbit m n) ≠ L m →
      L (orbit m n) ∈ Set.Ioo (1 / 4 : ℝ) (1 / 4 + w) := by
    intro n fail
    have xpos : 0 < orbit m n := zero_lt_one.trans_le (orbit_mem hm n).1
    have mem : orbit m n ∈ Set.Ioo ((2 : ℝ) ^ (1 / 4 : ℝ)) (2 ^ (1 / 4 + w)) := by
      by_contra out
      exact fail (pays _ (orbit_mem hm n) out)
    have lo := (Real.logb_lt_logb_iff two apos xpos).mpr mem.1
    have hi := (Real.logb_lt_logb_iff two xpos bpos).mpr mem.2
    rw [la] at lo
    rw [lb] at hi
    exact ⟨lo, hi⟩
  refine ⟨f, rooted, strict, piece, differs, fun n fail k h1 hk => ?_⟩
  by_contra fail'
  have p := inside n fail
  have p' := inside (n + k) fail'
  rw [log_orbit hm] at p p'
  have close : |(k : ℝ) * L m - (((turns m (n + k) : ℤ) - (turns m n : ℤ) : ℤ) : ℝ)| < w := by
    rw [abs_lt]
    push_cast at p' ⊢
    constructor <;> linarith [p.1, p.2, p'.1, p'.2]
  linarith [far k h1 hk ((turns m (n + k) : ℤ) - (turns m n : ℤ))]

/-! Totals between arrivals see a reading only at their two ends. -/

/-- Add one tent inside an interval that contains neither the root nor the first
arrival. The total between any two arrivals outside the interval keeps its
logarithmic value, on any walk and over any number of moves. -/
theorem endpoint_tests_admit_rival {m : ℝ} (hm : m ∈ Set.Ico 1 2) {a b : ℝ}
    (ha : 1 < a) (hab : a < b) (hb : b < 2) (first : m ∉ Set.Ioo a b) :
    ∃ f : ℝ → ℝ, Rooted f ∧ StrictMonoOn f (Set.Ico 1 2) ∧ f m - f 1 = L m ∧
      (∀ i j : ℕ, orbit m i ∉ Set.Ioo a b → orbit m j ∉ Set.Ioo a b →
        f (orbit m j) + turns m j - (f (orbit m i) + turns m i) = ((j : ℝ) - i) * L m) ∧
      ¬ Set.EqOn f L (Set.Ico 1 2) := by
  have two : (1 : ℝ) < 2 := by norm_num
  have apos : (0 : ℝ) < a := by linarith
  have bpos : (0 : ℝ) < b := by linarith
  have α0 : 0 < L a := Real.logb_pos two ha
  have αβ : L a < L b := (Real.logb_lt_logb_iff two apos bpos).mpr hab
  have β1 : L b < 1 := (log_mem (show b ∈ Set.Ico 1 2 from ⟨by linarith, hb⟩)).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (L a + L b) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (L b - L a) / 2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x = L x + tent (1 / 2) c r (L x) := ⟨_, fun _ => rfl⟩
  have vanishes : ∀ s ∈ Set.Ico (0 : ℝ) 1, s ∉ Set.Ioo (L a) (L b) → tent (1 / 2) c r s = 0 :=
    fun s hs out => tent_eq_zero
      (far_of_outside α0.le β1.le (by linarith) (by linarith) hs out)
  have flat : ∀ x ∈ Set.Ico (1 : ℝ) 2, x ∉ Set.Ioo a b → f x = L x := by
    intro x hx out
    have xpos : 0 < x := zero_lt_one.trans_le hx.1
    have phase : L x ∉ Set.Ioo (L a) (L b) := fun h => out
      ⟨(Real.logb_lt_logb_iff two apos xpos).mp h.1, (Real.logb_lt_logb_iff two xpos bpos).mp h.2⟩
    rw [hf, vanishes _ (log_mem hx) phase, add_zero]
  have increasing : StrictMonoOn f (Set.Ico 1 2) := by
    intro x hx y hy lt
    have order : L x < L y := (Real.logb_lt_logb_iff two (zero_lt_one.trans_le hx.1)
      (zero_lt_one.trans_le hy.1)).mpr lt
    have h := tent_drop (κ := 1 / 2) (c := c) (r := r) (by norm_num) (by linarith) order.le
    rw [hf, hf]
    linarith
  have root : f 1 = 0 := by
    rw [flat 1 (by norm_num) fun inside => by linarith [inside.1], Real.logb_one]
  refine ⟨f, ⟨root, fun x hx => ⟨?_, ?_⟩⟩, increasing, ?_, ?_, ?_⟩
  · rcases hx.1.eq_or_lt with rfl | above
    · exact root.ge
    · exact root ▸ (increasing (by norm_num) hx above).le
  · have lx := log_mem hx
    have h := tent_drop (κ := 1 / 2) (c := c) (r := r) (by norm_num) (by linarith) lx.2.le
    have wrap := tent_sub_natCast (1 / 2) c r 1 1
    simp only [Nat.cast_one, sub_self] at wrap
    have zero := vanishes 0 (by norm_num) fun inside => by linarith [inside.1]
    rw [hf]
    linarith [lx.2]
  · rw [flat m hm first, root, sub_zero]
  · intro i j hi hj
    rw [flat _ (orbit_mem hm j) hj, flat _ (orbit_mem hm i) hi, log_orbit hm, log_orbit hm]
    ring
  · intro eq
    have c0 : 0 ≤ c := by linarith
    have c1 : c < 1 := by linarith
    have xmem : (2 : ℝ) ^ c ∈ Set.Ico (1 : ℝ) 2 :=
      ⟨Real.one_le_rpow two.le c0, by simpa using Real.rpow_lt_rpow_of_exponent_lt two c1⟩
    have lx : L ((2 : ℝ) ^ c) = c := Real.logb_rpow (by norm_num) (by norm_num)
    have peak : tent (1 / 2) c r c = 1 / 2 * r := by
      rw [tent, Int.fract_eq_self.mpr ⟨c0, c1⟩, sub_self, abs_zero, sub_zero,
        max_eq_right (by linarith)]
    have same := eq xmem
    rw [hf, lx, peak] at same
    linarith

/-- On every walk the totals between post-halving arrivals leave the reading free
above the factor. Each such total is exact for a rival that is not the logarithm. -/
theorem halved_ends_admit_rival {m : ℝ} (hm : m ∈ Set.Ioo 1 2) :
    ∃ f : ℝ → ℝ, Rooted f ∧ StrictMonoOn f (Set.Ico 1 2) ∧ f m - f 1 = L m ∧
      (∀ i j : ℕ, carry m (orbit m i) = 1 → carry m (orbit m j) = 1 →
        f (orbit m (j + 1)) + turns m (j + 1) - (f (orbit m (i + 1)) + turns m (i + 1)) =
          ((j : ℝ) - i) * L m) ∧
      ¬ Set.EqOn f L (Set.Ico 1 2) := by
  have hm' : m ∈ Set.Ico 1 2 := ⟨hm.1.le, hm.2⟩
  have halved : ∀ i : ℕ, carry m (orbit m i) = 1 →
      orbit m (i + 1) ∉ Set.Ioo ((m + 2) / 2) ((m + 6) / 4) := by
    intro i half inside
    have wraps : ¬ m * orbit m i < 2 := by
      intro stays
      simp [carry, stays] at half
    have short := mul_lt_mul_of_pos_left (orbit_mem hm' i).2 (zero_lt_one.trans hm.1)
    have below : orbit m (i + 1) < m := by
      rw [orbit_succ, step, if_neg wraps]
      linarith
    linarith [inside.1, hm.2]
  obtain ⟨f, rooted, strict, piece, pairs, differs⟩ := endpoint_tests_admit_rival hm'
    (a := (m + 2) / 2) (b := (m + 6) / 4) (by linarith [hm.1]) (by linarith [hm.2])
    (by linarith [hm.2]) fun inside => by linarith [inside.1, hm.2]
  refine ⟨f, rooted, strict, piece, fun i j hi hj => ?_, differs⟩
  rw [pairs (i + 1) (j + 1) (halved i hi) (halved j hj)]
  push_cast
  ring

/-! The walk by three halves and the bent rival of the halving-endpoint comparison. -/

/-- The bent rival pays its first piece on every move that starts in `[4/3, 3/2]`.
On the walk these are the move out of the first arrival `3/2` and every move
from one halving straight to the next. -/
theorem rival_pays_between_halvings {x : ℝ} (hx : x ∈ Set.Icc (4 / 3 : ℝ) (3 / 2)) :
    stride ConsecutiveCopies.rival (3 / 2) x =
      ConsecutiveCopies.firstPiece ConsecutiveCopies.rival := by
  have piece := ConsecutiveCopies.halving_endpoint_counterexample.2.2.1
  have wraps : ¬ (3 / 2 : ℝ) * x < 2 := by linarith [hx.1]
  have low : (3 / 2 : ℝ) * x / 2 ≤ 3 / 2 := by linarith [hx.2]
  have x0 : x ≠ 0 := by linarith [hx.1]
  have turn : L (3 / 4) + 1 = L (3 / 2) := by
    rw [show (3 / 2 : ℝ) = 3 / 4 * 2 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  rw [piece, stride, step, carry, if_neg wraps, if_neg wraps, ConsecutiveCopies.rival,
    ConsecutiveCopies.rival, ConsecutiveCopies.bend, ConsecutiveCopies.bend, if_pos low,
    if_pos hx.2, show (3 / 2 : ℝ) * x / 2 = 3 / 4 * x by ring,
    Real.logb_mul (by norm_num) x0]
  push_cast
  linarith

/-- Checks confined to moves that start in `[4/3, 3/2]` never recognize the
logarithm, however many of them are made. Each such move ends just after a
halving, and it starts just after one unless it is the move out of `3/2`. -/
theorem halving_pairs_do_not_recognize :
    ¬ Recognizes (3 / 2) {n | orbit (3 / 2) n ∈ Set.Icc (4 / 3 : ℝ) (3 / 2)} := by
  intro recognizes
  obtain ⟨rooted, strict, -, -, wrong, -⟩ := ConsecutiveCopies.halving_endpoint_counterexample
  have eq := recognizes _ rooted strict.monotoneOn fun n hn => rival_pays_between_halvings hn
  exact wrong.ne (eq (orbit_mem (by constructor <;> norm_num) 3))

end Landfall.DenseChecks
