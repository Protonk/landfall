import Arithmetic.CarryRateDigits
import Arithmetic.HalvingBookmarks

namespace OpeningStride

open Landfall CarryClock CarryCells

theorem opening_phase {m : ℝ} (hm : m ∈ Set.Ioo 1 2) (n : ℕ) :
    Real.logb 2 (orbit m n) / Real.logb 2 m =
      n - (turns m n : ℝ) / Real.logb 2 m := by
  rw [log_orbit ⟨hm.1.le, hm.2⟩]
  field_simp [(Real.logb_pos (by norm_num : (1 : ℝ) < 2) hm.1).ne']

theorem induced_lift (θ : ℝ) :
    1 - Int.fract (1 / θ) = -(1 / θ) + (⌊1 / θ⌋ + 1 : ℤ) := by
  simp only [Int.fract, Int.cast_add, Int.cast_one]; ring

theorem tape :
    (List.range 5).map (arrival (3/2)) = [false,true,false,true,false] := by
  norm_num [List.range_succ, arrival, carry, orbit, step]

theorem refinement : read (arrival (3/2)) 5 = [true,false,false] := by
  norm_num [CarryCells.read, update, arrival, carry, orbit, step, SternBrocot.cell, SternBrocot.Cell.child, SternBrocot.Cell.descend, SternBrocot.root]

-- Any irrational stride in this observed cell has these two ordinary CF digits.
theorem certified_digits {θ : ℝ} (lo : 1/2 < θ) (hi : θ < 3/5) :
    ⌊θ⁻¹⌋₊ = 1 ∧ ⌊CarryRateDigits.nextTail θ⁻¹⌋₊ = 1 ∧
      2 ≤ ⌊CarryRateDigits.nextTail (CarryRateDigits.nextTail θ⁻¹)⌋₊ := by
  have h : 5/3 < θ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) (by linarith)]; norm_num; linarith
  have j : θ⁻¹ < 2 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have a : ⌊θ⁻¹⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.mpr (by norm_num; constructor <;> linarith)
  have b : 1 < (θ⁻¹ - 1)⁻¹ := one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩
  have c : (θ⁻¹ - 1)⁻¹ < 3/2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have d : ⌊(θ⁻¹ - 1)⁻¹⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.mpr (by norm_num; constructor <;> linarith)
  simp only [CarryRateDigits.nextTail, a, Nat.cast_one, d, true_and]
  apply Nat.le_floor
  rw [le_inv_comm₀ (by norm_num) (by linarith)]
  norm_num
  linarith

theorem five_tick_cell :
    Real.logb 2 (3/2) ∈ Set.Ioo (1/2) (3/5) := by
  have bin : (3/2 : ℝ) ∈ Set.Ico 1 2 := by constructor <;> norm_num
  have irr : Irrational (Real.logb 2 (3/2)) := by
    simpa using rational_factor (q := 3/2) (by norm_num) (by norm_num)
  have inside := interior (log_mem bin) irr (arrival_produces bin) 5
  rw [refinement] at inside
  norm_num [SternBrocot.cell, SternBrocot.root, SternBrocot.Cell.descend,
    SternBrocot.Cell.child, SternBrocot.Cell.left, SternBrocot.Cell.right] at inside ⊢
  exact inside

open HalvingBookmarks MovePassage
local notation "m" => (3 / 2 : ℝ)
local notation "θ" => (Real.logb 2 m)

theorem return_angle : 2 - 1 / θ = 1 - Int.fract (1 / θ) := by
  obtain ⟨lo, hi⟩ := five_tick_cell
  have pos : 0 < θ := by linarith
  have digit : ⌊1 / θ⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    constructor
    · rw [Int.cast_one]
      apply (le_div_iff₀ pos).mpr
      linarith
    · push_cast
      apply (div_lt_iff₀ pos).mpr
      linarith
  rw [Int.fract, digit]
  push_cast
  ring

noncomputable def reportPhase (first i : ℕ) :=
  Real.logb 2 (orbit m (moveAt first i + 1)) / θ

theorem next_opening {first : ℕ} (h : Halves first) (i : ℕ) :
    reportPhase first (i+1) =
      Int.fract (reportPhase first i + (1 - Int.fract (1/θ))) := by
  let n := moveAt first i
  let k := moveAt first (i+1)
  have count : turns m (k+1) = turns m (n+1) + 1 := by
    rw [show k = moveAt first (i+1) from rfl, show n = moveAt first i from rfl,
      turns_at_report h, turns_at_report h, Nat.add_assoc]
  have hm : m ∈ Set.Ioo 1 2 := by constructor <;> norm_num
  have pos : 0 < θ := Real.logb_pos (by norm_num) hm.1
  have native := endpoint_band h (i+1)
  change (1 : ℚ) ≤ rootAt (k+1) ∧ rootAt (k+1) < 3/2 at native
  have bin : orbit m (k+1) ∈ Set.Ico 1 m := by
    rw [← rootAt_cast]; constructor
    · exact_mod_cast native.1
    · rw [show m = ((3/2 : ℚ) : ℝ) by norm_num]
      exact_mod_cast native.2
  have band : 0 ≤ reportPhase first (i+1) ∧ reportPhase first (i+1) < 1 := by
    change 0 ≤ Real.logb 2 (orbit m (k+1))/θ ∧ _ < 1
    exact ⟨div_nonneg (Real.logb_nonneg (by norm_num) bin.1) pos.le,
      (div_lt_one pos).mpr (Real.logb_lt_logb (by norm_num)
        (zero_lt_one.trans_le bin.1) bin.2)⟩
  have lift : reportPhase first i + (1 - Int.fract (1/θ)) =
      reportPhase first (i+1) + ((n : ℤ) - k + ⌊1/θ⌋ + 1 : ℤ) := by
    change Real.logb 2 (orbit m (n+1))/θ + _ = Real.logb 2 (orbit m (k+1))/θ + _
    rw [opening_phase hm, opening_phase hm, count, induced_lift]
    push_cast
    ring
  rw [lift, Int.fract_add_intCast, Int.fract_eq_self.mpr band]

end OpeningStride
