import Arithmetic.Pulse

/-! Fixed-precision displacement words for Landfall's affine logarithm.
The rational program is `mark`. Real logarithms occur only in its specification. -/
namespace Landfall.AffinePower

/-- A decrease of the fractional part borrows one cell. -/
theorem floor_difference (i j : ℤ) {u v : ℝ}
    (hu : u ∈ Set.Ico 0 1) (hv : v ∈ Set.Ico 0 1) :
    ⌊((j : ℝ) + v) - ((i : ℝ) + u)⌋ = j - i - (if v < u then 1 else 0) := by
  obtain ⟨ul, uh⟩ := hu
  obtain ⟨vl, vh⟩ := hv
  split <;> apply Int.floor_eq_iff.mpr <;> push_cast <;> constructor <;> linarith

/-- Once both point cells are right, comparison with this tie is exact precisely
when the placed offsets give the same borrow as the native fractional parts. -/
theorem matching_difference_iff (i j : ℤ) {u v held arrival : ℝ}
    (hu : u ∈ Set.Ico 0 1) (hv : v ∈ Set.Ico 0 1)
    (hh : held ∈ Set.Ico 0 1) (ha : arrival ∈ Set.Ico 0 1) :
    ⌊((j : ℝ) + arrival) - ((i : ℝ) + held)⌋ = ⌊((j : ℝ) + v) - ((i : ℝ) + u)⌋ ↔
      (arrival < held ↔ v < u) := by
  rw [floor_difference _ _ hh ha, floor_difference _ _ hu hv]
  by_cases placed : arrival < held <;> by_cases native : v < u <;> simp [placed, native]
  omega

/-- In cell units, keep the binade index and use the affine mantissa for the
position within the cell. -/
noncomputable def lift (z : ℝ) : ℝ := (⌊z⌋ : ℝ) + ((2 : ℝ) ^ Int.fract z - 1)

private theorem mantissa_range (z : ℝ) : (2 : ℝ) ^ Int.fract z - 1 ∈ Set.Ico 0 1 := by
  have lo := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (Int.fract_nonneg z)
  have hi := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (Int.fract_lt_one z)
  rw [Real.rpow_one] at hi
  exact ⟨by linarith, by linarith⟩

private theorem lift_difference (v u : ℝ) : ⌊lift v - lift u⌋ = ⌊v - u⌋ := by
  calc
    ⌊lift v - lift u⌋ =
        ⌊((⌊v⌋ : ℝ) + Int.fract v) - ((⌊u⌋ : ℝ) + Int.fract u)⌋ := by
      unfold lift
      apply (matching_difference_iff _ _ ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
        ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩ (mantissa_range u) (mantissa_range v)).mpr
      simp only [sub_lt_sub_iff_right, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    _ = ⌊v - u⌋ := by rw [Int.floor_add_fract, Int.floor_add_fract]

noncomputable def reading (p : ℕ) (x : ℝ) : ℝ :=
  lift (2 ^ p * Real.logb 2 x) / 2 ^ p

/-- In particular this holds for every ordered pair in the native binade. -/
theorem all_pairs (p : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ⌊(2 : ℝ) ^ p * (reading p y - reading p x)⌋ =
      ⌊(2 : ℝ) ^ p * Real.logb 2 (y / x)⌋ := by
  calc
    _ = ⌊lift (2 ^ p * Real.logb 2 y) - lift (2 ^ p * Real.logb 2 x)⌋ := by
      congr 1
      unfold reading
      field_simp
    _ = _ := by rw [lift_difference, Real.logb_div hy.ne' hx.ne', mul_sub]

/-- For native input a / 2^n, e is the top bit of a^(2^p). The expression
below is a single integer divided by 2^(e+p), even on an unreduced name. -/
def mark (p a n : ℕ) : ℚ :=
  let M := 2 ^ p
  let N := a ^ M
  let e := N.log2
  let numerator : ℤ := ((e : ℤ) - (n * M : ℕ) - 1) * 2 ^ e + N
  (numerator : ℚ) / 2 ^ (e + p)

private theorem lift_normalized (k : ℤ) {r : ℝ} (hr : r ∈ Set.Ico 1 2) :
    lift ((k : ℝ) + Real.logb 2 r) = (k : ℝ) + (r - 1) := by
  have h := Pulse.log_normalized hr
  simp only [lift, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h, add_zero,
    Int.fract_intCast_add, Int.fract_eq_self.mpr h,
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (zero_lt_one.trans_le hr.1)]

/-- The dyadic program realizes the analytic reading at every positive native name. -/
theorem mark_eq_reading (p a n : ℕ) (ha : 0 < a) :
    (mark p a n : ℝ) = reading p ((a : ℝ) / 2 ^ n) := by
  let M := 2 ^ p
  let N := a ^ M
  let e := N.log2
  let k : ℤ := (e : ℤ) - (n * M : ℕ)
  let r : ℝ := (N : ℝ) / 2 ^ e
  have posN : 0 < N := pow_pos ha M
  have hr : r ∈ Set.Ico 1 2 := by
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ e)).mpr
      rw [one_mul]
      exact_mod_cast Nat.log2_self_le posN.ne'
    · apply (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ e)).mpr
      rw [mul_comm, ← pow_succ]
      exact_mod_cast (Nat.lt_log2_self : N < 2 ^ (N.log2 + 1))
  have aPos : 0 < (a : ℝ) := by exact_mod_cast ha
  have logR : Real.logb 2 r = M * Real.logb 2 a - e := by
    dsimp only [r, N]
    rw [Nat.cast_pow, Real.logb_div (pow_pos aPos M).ne' (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have scale : (2 : ℝ) ^ p * Real.logb 2 ((a : ℝ) / 2 ^ n) = (k : ℝ) + Real.logb 2 r := by
    rw [logR, Real.logb_div aPos.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    dsimp [k, M]
    push_cast
    ring
  rw [reading, scale, lift_normalized k hr]
  dsimp only [mark, k, r, e, N, M]
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem mark_displacement (p a n b m : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ⌊(2 : ℝ) ^ p * ((mark p b m : ℝ) - (mark p a n : ℝ))⌋ =
      ⌊(2 : ℝ) ^ p * Real.logb 2 (((b : ℝ) / 2 ^ m) / ((a : ℝ) / 2 ^ n))⌋ := by
  rw [mark_eq_reading _ _ _ hb, mark_eq_reading _ _ _ ha]
  exact all_pairs p (by positivity) (by positivity)

theorem native_step (a n : ℕ) (bit : Bool) :
    ((2 * a + bit.toNat : ℕ) : ℚ) / 2 ^ (n + 1) =
      (a : ℚ) / 2 ^ n + (bit.toNat : ℚ) / 2 ^ (n + 1) := by
  push_cast
  rw [pow_succ]
  field_simp

/-- Applying this advance to the held mark gives the mark at the new native point. -/
def advance (p a n : ℕ) (bit : Bool) : ℚ :=
  mark p (2 * a + bit.toNat) (n + 1) - mark p a n

theorem apply_advance (p a n : ℕ) (bit : Bool) :
    mark p a n + advance p a n bit = mark p (2 * a + bit.toNat) (n + 1) := by
  unfold advance
  ring

theorem advance_zero (p a n : ℕ) (ha : 0 < a) : advance p a n false = 0 := by
  suffices h : (mark p (2 * a) (n + 1) : ℝ) = (mark p a n : ℝ) by
    simpa [advance, sub_eq_zero] using (Rat.cast_injective (α := ℝ) h)
  rw [mark_eq_reading _ _ _ (by omega), mark_eq_reading _ _ _ ha]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

theorem residual_example : mark 1 3 1 = 9/16 ∧ 2^25 < (3 : ℕ)^16 := by decide +kernel

theorem affine_tie_at_011 : ⌊32 * mark 5 11 3⌋ = 14 ∧ mark 5 11 3 < 59/128 := by decide +kernel

end Landfall.AffinePower

open Landfall in
/-- Independent finite check against the maintained rational squaring reader. -/
def main : IO Unit := do
  let depth := 6
  let size := 2 ^ depth
  let mut count := 0
  for p in [1:7] do
    let marks := (Array.range size).map fun j => AffinePower.mark p (size + j) depth
    for i in [:size] do
      for j in [i:size] do
        let ratio := ((size + j : ℕ) : ℚ) / (size + i : ℕ)
        let expected := Reader.address (Pulse.word Pulse.squareStep p ratio)
        let measured := ⌊(2 : ℚ)^p * (marks[j]! - marks[i]!)⌋
        unless measured = (expected : ℤ) do
          throw <| IO.userError s!"p={p}, addresses {i},{j}: measured {measured}, expected {expected}"
        count := count + 1
  IO.println s!"{count} ordered-pair comparisons passed (depth 6, precisions 1 through 6)."
