import Arithmetic.PulseHorizon

namespace Landfall.Rising

open Pulse
open LastBit (spacing)

/-- Offline integer test for the first nontrivial horizon. Both binade and phase ties go up. -/
def bit (m j : ℕ) : Bool :=
  let b := 2 * (2^m + j)
  decide (2 * b ^ (2^(m+1)) ≤ (b+1) ^ (2^(m+1)))

noncomputable def phase (m j : ℕ) := Real.logb 2 (nativeRatio (2^m+j))

theorem reference_phase (k : ℕ) (p : List Bool) : reference k p = phaseWord k (phase p.length (Reader.address p)) := by
  rw [reference_log, ratio_at_marks]; rfl

theorem phase_at_edge (m j : ℕ) : phase m j = Real.logb 2 (1 + spacing m / SquareCarry.edge m j) := by
  unfold phase nativeRatio spacing SquareCarry.edge
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

theorem bit_iff (m j : ℕ) : bit m j = true ↔ spacing m ≤ phase m j := by
  let b := 2*(2^m+j)
  have bp : 0 < b := by dsimp [b]; positivity
  have test := powers_le_iff (b+1) b (2^(m+1)) 1 (by omega) bp
  simp only [bit, decide_eq_true_eq, spacing]
  rw [div_le_iff₀ (by positivity)]
  simpa [phase, nativeRatio, b, mul_comm] using test

theorem bit_residual (m j : ℕ) : bit m j = true ↔ 0 ≤ LastBit.increment m j := by
  rw [bit_iff, phase_at_edge, LastBit.increment, sub_nonneg]

theorem bit_at_prefix (p : List Bool) : bit p.length (Reader.address p) = true ↔
    LastBit.residual p ≤ LastBit.residual (p ++ [true]) := by
  rw [bit_residual, ← ReadingPair.taken_increment, sub_nonneg]

theorem bit_cut (m j : ℕ) : bit m j = true ↔
    SquareCarry.edge m j ≤ spacing m / ((2:ℝ) ^ spacing m - 1) := by
  let h := spacing m
  let a := SquareCarry.edge m j
  have hp : 0 < h := by dsimp [h, spacing]; positivity
  have ap : 0 < a := by dsimp [a, SquareCarry.edge]; positivity
  have den : 0 < (2:ℝ)^h - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hp)
  rw [bit_iff, phase_at_edge, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  change (2:ℝ)^h ≤ 1 + h/a ↔ a ≤ h / (2^h-1)
  rw [le_div_iff₀ den, ← sub_le_iff_le_add', le_div_iff₀ ap, mul_comm]

theorem zero_address (k : ℕ) : Reader.address (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ', Reader.address_snoc, ih]

private theorem norm (m j : ℕ) : phase m j ∈ Set.Ico 0 1 :=
  log_normalized (ratio_normalized (by positivity))

theorem waiting_zeros {k : ℕ} (p : List Bool) (hk : k ≤ p.length) :
    reference k p = List.replicate k false := by
  rw [reference_phase]
  apply phaseWord_of_interval (norm ..) _ _ (List.length_replicate ..)
  rw [zero_address, Nat.cast_zero, zero_add]
  refine ⟨mul_nonneg (by positivity) (norm ..).1, ?_⟩
  have scale := (lt_div_iff₀ (by positivity)).mp (PulseHorizon.log_ratio_lt_mesh p.length (Reader.address p))
  calc
    _ ≤ (2:ℝ)^p.length * phase p.length (Reader.address p) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (norm ..).1
    _ < 1 := by rwa [mul_comm]

theorem next_word (p : List Bool) : reference (p.length+1) p =
    List.replicate p.length false ++ [bit p.length (Reader.address p)] := by
  let m := p.length
  let j := Reader.address p
  let z := phase m j
  have bound : (2:ℝ)^(m+1) * z < 2 := by
    have h := (lt_div_iff₀ (by positivity)).mp (PulseHorizon.log_ratio_lt_mesh m j)
    change z * 2^m < 1 at h
    rw [pow_succ]; linarith
  have test := bit_iff m j
  rw [spacing, div_le_iff₀ (by positivity), mul_comm] at test
  rw [reference_phase]
  apply phaseWord_of_interval (norm ..) _ _ (by simp)
  rw [Reader.address_snoc, zero_address, Nat.mul_zero, Nat.zero_add]
  change ((bit m j).toNat : ℝ) ≤ 2^(m+1)*z ∧ 2^(m+1)*z < (bit m j).toNat + 1
  cases hb : bit m j with
  | false =>
    have low : ¬1 ≤ (2:ℝ)^(m+1)*z := fun h => by simpa [hb] using test.mpr h
    simpa using And.intro (mul_nonneg (by positivity : (0:ℝ) ≤ 2^(m+1)) (norm m j).1) (lt_of_not_ge low)
  | true =>
    norm_num only [Bool.toNat_true, Nat.cast_one, one_add_one_eq_two]
    exact ⟨test.mp hb, bound⟩

theorem depth_five : ∀ j : Fin 32, bit 5 j = decide (j.val ≤ 13) ∧ bit 5 j = !SquareCarry.carry 5 (32+j.val) := by
  decide +kernel

theorem depth_six_probe : SquareCarry.edge 6 27 = 91/64 ∧ bit 6 27 = true ∧ SquareCarry.carry 6 91 = true := by
  exact ⟨by norm_num [SquareCarry.edge], by decide +kernel, by decide⟩

private theorem log_two_upper : Real.log 2 < 3/4 := by
  have a := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<(35/32:ℝ)^8)
  rw [Real.log_pow] at a
  linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<35/32) (by norm_num : (35/32:ℝ) ≠ 1)]

/-- Uniform tests on the outer cylinders, valid even for their unused continuations. -/
theorem outer_bits (m j : ℕ) (hm : 2 ≤ m) :
    (SquareCarry.edge m j ≤ 5/4 → bit m j = true) ∧ (7/4 ≤ SquareCarry.edge m j → bit m j = false) := by
  let a := SquareCarry.edge m j
  let h := spacing m
  have ap : 0 < a := by dsimp [a, SquareCarry.edge]; positivity
  have hp : 0 < h := by dsimp [h, spacing]; positivity
  have hsmall : h ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (8:ℝ) = 2^3 := by norm_num
         _ ≤ 2^(m+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have reform : bit m j = true ↔ h * Real.log 2 ≤ Real.log (1+h/a) := by
    rw [bit_iff, phase_at_edge, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
  constructor
  · intro lo
    change a ≤ 5/4 at lo
    apply reform.mpr
    have lower := Real.le_log_one_add_of_nonneg (div_nonneg hp.le ap.le)
    have ratio : 2*(h/a)/(h/a+2) = 2*h/(h+2*a) := by field_simp
    rw [ratio] at lower
    apply le_trans (mul_le_mul_of_nonneg_left log_two_upper.le hp.le)
    apply le_trans _ lower
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp.le (show 0 ≤ 8/3 - (h+2*a) by linarith)]
  · intro hi
    change 7/4 ≤ a at hi
    apply Bool.eq_false_iff.mpr
    intro yes
    have claim := reform.mp yes
    have upper := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1+h/a)
      (ne_of_gt (by linarith [div_pos hp ap] : 1 < 1+h/a))
    have logtwo := Real.lt_log_one_add_of_pos (by norm_num : (0:ℝ)<1)
    norm_num at logtwo
    have bound : h/a ≤ h*(4/7) := (div_le_iff₀ ap).mpr (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hi)])
    linarith [mul_lt_mul_of_pos_left (show (4/7:ℝ) < Real.log 2 by linarith) hp]

end Landfall.Rising
