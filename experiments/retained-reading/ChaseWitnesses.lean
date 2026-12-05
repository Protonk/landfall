import Arithmetic.AffinePower
import Arithmetic.CarryClock

/-! Word comparisons, a nonlogarithmic installation that passes after two
consecutive halvings, and the stronger tests on adaptive histories. -/
namespace Landfall.ChaseWitnesses

/-- Decode the normalized native power from the affine mark in cell units. -/
theorem decode_power (k : ℤ) {r z : ℝ} (hr : r ∈ Set.Ico 1 2)
    (issued : z = (k : ℝ) + (r - 1)) :
    (2 : ℝ) ^ ⌊z⌋ * (1 + z - ⌊z⌋) = 2 ^ k * r := by
  have cell : ⌊z⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [cell, issued]
  ring

/-- Even if the later mark is freely chosen, a correct six-bit point word at
that arrival is incompatible with the six-bit difference from this old tie. -/
theorem six_bits_expose (arrived native : ℝ) (point : ⌊64 * arrived⌋ = ⌊64 * native⌋) :
    ⌊64 * (arrived - 9 / 16)⌋ ≠ ⌊64 * (native - Real.logb 2 (3 / 2))⌋ := by
  have gap : (37 : ℝ) < 64 * Real.logb 2 (3 / 2) := by
    exact_mod_cast (Pulse.powers_lt_iff 3 2 64 37 (by decide) (by decide)).mp (by decide +kernel)
  have aligned : ⌊64 * (arrived - 9 / 16)⌋ = ⌊64 * native⌋ - 36 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    obtain ⟨lo, hi⟩ := Int.floor_eq_iff.mp point
    constructor <;> linarith
  intro same
  have lower := (Int.floor_eq_iff.mp (same.symm.trans aligned)).1
  push_cast at lower
  linarith [Int.lt_floor_add_one (64 * native)]

private theorem same_cell_close {s t : ℝ} (same : ⌊s⌋ = ⌊t⌋) : |s - t| < 1 := by
  obtain ⟨lo, hi⟩ := Int.floor_eq_iff.mp same
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]

/-- A point and an old-tie test at a fresh arrival constrain the old mark
itself, even if the old point is never visited again. -/
theorem retested_tie {M held nativeHeld arrived native : ℝ}
    (point : ⌊M * arrived⌋ = ⌊M * native⌋)
    (pair : ⌊M * (arrived - held)⌋ = ⌊M * (native - nativeHeld)⌋) :
    |M * (held - nativeHeld)| < 2 := by
  have h₁ := same_cell_close point
  have h₂ := same_cell_close pair
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Any strictly increasing replacement for the logarithmic mantissa,
with offsets in the unit cell, preserves the word for every pair of ties. -/
theorem same_words {g : ℝ → ℝ} (inCell : Set.MapsTo g (Set.Ico 1 2) (Set.Ico 0 1))
    (mono : StrictMonoOn g (Set.Ico 1 2)) (i j : ℤ) {r s : ℝ}
    (hr : r ∈ Set.Ico 1 2) (hs : s ∈ Set.Ico 1 2) :
    ⌊((j : ℝ) + g s) - ((i : ℝ) + g r)⌋ =
      ⌊((j : ℝ) + Real.logb 2 s) - ((i : ℝ) + Real.logb 2 r)⌋ := by
  apply (AffinePower.matching_difference_iff i j (Pulse.log_normalized hr)
    (Pulse.log_normalized hs) (inCell hr) (inCell hs)).mpr
  exact (mono.lt_iff_lt hs hr).trans (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
    (zero_lt_one.trans_le hs.1) (zero_lt_one.trans_le hr.1)).symm

private noncomputable abbrev a : ℝ := 9 / 8
private noncomputable abbrev d : ℝ := 729 / 4096

/-- The four adjacent bands of the installed reader, followed by its return
to the affine offset at the upper end of the cell. -/
noncomputable def guardedOffset (r : ℝ) : ℝ :=
  if r ≤ a then a ^ 3 * (r - 1)
  else if r ≤ a ^ 2 then d + a ^ 2 * (r - a)
  else if r ≤ a ^ 3 then 2 * d + a * (r - a ^ 2)
  else if r ≤ a ^ 4 then 3 * d + (r - a ^ 3)
  else if r ≤ 7463 / 4096 then 4 * d + (r - a ^ 4) / 2
  else r - 1

theorem guarded_order : StrictMono guardedOffset := by
  intro r s hrs
  unfold guardedOffset
  split_ifs <;> norm_num [a, d] at * <;> linarith

theorem guarded_endpoints : guardedOffset 1 = 0 ∧ guardedOffset 2 = 1 := by
  norm_num [guardedOffset, a, d]

theorem guarded_words (i j : ℤ) {r s : ℝ} (hr : r ∈ Set.Ico 1 2) (hs : s ∈ Set.Ico 1 2) :
    ⌊((j : ℝ) + guardedOffset s) - ((i : ℝ) + guardedOffset r)⌋ =
      ⌊((j : ℝ) + Real.logb 2 s) - ((i : ℝ) + Real.logb 2 r)⌋ := by
  apply same_words _ (guarded_order.strictMonoOn _) i j hr hs
  intro x hx
  simpa only [Set.mem_Ico, guarded_endpoints.1, guarded_endpoints.2] using
    And.intro (guarded_order.monotone hx.1) (guarded_order hx.2)

private theorem offset_copy {r : ℝ} (lo : 1 ≤ r) (hi : r ≤ a ^ 3) :
    guardedOffset (a * r) = guardedOffset r + d := by
  unfold guardedOffset
  split_ifs <;> norm_num [a, d] at * <;> linarith

noncomputable def guardedMark (x : ℝ) : ℝ :=
  if x ^ 2 < 2 then guardedOffset (x ^ 2) / 2
  else (1 + guardedOffset (x ^ 2 / 2)) / 2

/-- Looking back two steps, two halvings are exactly the observable gate
whose physical arrivals lie below 9/8. -/
theorem two_halvings {u x : ℝ} (hu : u ∈ Set.Ico 1 2) {c : ℕ} (hc : c ≤ 2)
    (history : x * 2 ^ c = (3 / 2 : ℝ) ^ 2 * u) : c = 2 ↔ x < 9 / 8 := by
  interval_cases c <;> norm_num at history ⊢ <;> linarith [hu.1, hu.2]

theorem calibration : guardedMark 1 = 0 ∧ guardedMark (3 / 2) = 4825 / 8192 := by
  norm_num [guardedMark, guardedOffset, a, d]

/-- From every gated position the next physical arrivals use zero then one
halving. Their advances from the held mark are one and two calibrated copies. -/
theorem guarded_copies {x : ℝ} (hx : x ∈ Set.Ico 1 (9 / 8 : ℝ)) :
    guardedMark (3 * x / 2) - guardedMark x = 4825 / 8192 ∧
    guardedMark (9 * x / 8) - guardedMark x + 1 = 2 * (4825 / 8192) := by
  have lo : 1 ≤ x ^ 2 := by nlinarith [hx.1, sq_nonneg (x - 1)]
  have hi : x ^ 2 < (9 / 8 : ℝ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 9 / 8 + x by linarith [hx.1])]
  have first := offset_copy lo (show x ^ 2 ≤ a ^ 3 by dsimp [a]; linarith)
  have second := offset_copy (r := a * x ^ 2) (by dsimp [a]; linarith) (by dsimp [a]; linarith)
  have mid : (3 * x / 2) ^ 2 / 2 = a * x ^ 2 := by unfold a; ring
  have last : (9 * x / 8) ^ 2 = a * (a * x ^ 2) := by unfold a; ring
  simp only [guardedMark, if_pos (show x ^ 2 < 2 by linarith),
    if_neg (show ¬ (3 * x / 2) ^ 2 < 2 by nlinarith),
    if_pos (show (9 * x / 8) ^ 2 < 2 by nlinarith)]
  rw [mid, last]
  dsimp [d] at first second
  constructor <;> linarith

open CarryClock

private theorem gated_strides {x : ℝ} (hx : x ∈ Set.Ico 1 (9 / 8 : ℝ)) :
    stride guardedMark (3 / 2) x = 4825 / 8192 ∧
    stride guardedMark (3 / 2) (step (3 / 2) x) = 4825 / 8192 := by
  have below : (3 / 2 : ℝ) * x < 2 := by linarith [hx.2]
  have above : ¬ (3 / 2 : ℝ) * (3 / 2 * x) < 2 := by linarith [hx.1]
  have first : (3 / 2 : ℝ) * x = 3 * x / 2 := by ring
  have second : (3 / 2 : ℝ) * (3 / 2 * x) / 2 = 9 * x / 8 := by ring
  simp only [stride, step, carry, if_pos below, if_neg above, Nat.cast_zero, Nat.cast_one, add_zero]
  rw [second, first]
  obtain ⟨one, two⟩ := guarded_copies hx
  exact ⟨one, by linarith⟩

/-- The score runs on the actual orbit. The two preceding carry bits open the
gate and the next two lifted strides both equal the original calibration. -/
theorem after_two_halvings (n : ℕ) (previous : carry (3 / 2) (orbit (3 / 2) n) = 1)
    (last : carry (3 / 2) (orbit (3 / 2) (n + 1)) = 1) :
    stride guardedMark (3 / 2) (orbit (3 / 2) (n + 2)) = 4825 / 8192 ∧
    stride guardedMark (3 / 2) (orbit (3 / 2) (n + 3)) = 4825 / 8192 := by
  have hm : (3 / 2 : ℝ) ∈ Set.Ico 1 2 := by constructor <;> norm_num
  have a₁ := step_carry (3 / 2) (orbit (3 / 2) n)
  have a₂ := step_carry (3 / 2) (orbit (3 / 2) (n + 1))
  rw [previous, pow_one, ← orbit_succ] at a₁
  rw [last, pow_one, ← orbit_succ] at a₂
  have gate : orbit (3 / 2) (n + 2) < 9 / 8 := by
    linarith [(orbit_mem hm n).2]
  exact gated_strides ⟨(orbit_mem hm (n + 2)).1, gate⟩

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
