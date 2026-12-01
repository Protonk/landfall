import Arithmetic.SixBit

namespace Landfall.OriginBudget

open SixBit (originGap Uniform register)
abbrev machine := register true true
abbrev score := machine.score

/-- The three errors away from the origin can absorb at most 3τ of the discrepancy. -/
theorem origin_floor {w τ} (fit : Uniform (score w) τ) : originGap - 3 * τ ≤ score w 0 := by
  have balance := SixBit.origin_balance true w
  have gap := SixBit.origin_gap.1
  rw [SixBit.target_zero] at gap
  dsimp only at balance
  linarith only [balance, gap, (abs_le.mp (fit 7)).1, (abs_le.mp (fit 24)).1, (abs_le.mp (fit 31)).2]

def mix {σ} (t : ℝ) (a b : Reader.Charge σ) : Reader.Charge σ :=
  fun i s bit => (1 - t) * a i s bit + t * b i s bit

private theorem run_mix {σ} (step : ℕ → σ → Bool → σ) (t : ℝ) (a b : Reader.Charge σ) (i s xs) :
    Reader.run step (mix t a b) i s xs =
      (1 - t) * Reader.run step a i s xs + t * Reader.run step b i s xs := by
  induction xs generalizing i s with
  | nil => simp [Reader.run]
  | cons bit rest ih => simp only [Reader.run, mix, ih]; ring

private theorem uniform_mix {a b A B t} (ta : 0 ≤ t) (tb : t ≤ 1)
    (fa : Uniform (score a) A) (fb : Uniform (score b) B) :
    Uniform (score (mix t a b)) ((1 - t) * A + t * B) := by
  intro j
  change |Reader.run _ (mix t a b) _ _ _ - _| ≤ _
  rw [run_mix]
  change |(1 - t) * score a j + t * score b j - SixBit.target j| ≤ _
  rw [show (1 - t) * score a j + t * score b j - SixBit.target j =
      (1 - t) * (score a j - SixBit.target j) + t * (score b j - SixBit.target j) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr tb), abs_of_nonneg ta]
    exact add_le_add (mul_le_mul_of_nonneg_left (fa j) (sub_nonneg.mpr tb))
      (mul_le_mul_of_nonneg_left (fb j) ta))

/-- Interpolate the two legal endpoint weightings on the very same transition table. -/
theorem intermediate_attained {b : ℝ} (hb : 0 ≤ b) (hB : b ≤ originGap / 4) :
    ∃ w, score w 0 = b ∧ Uniform (score w) ((originGap - b) / 3) := by
  obtain ⟨a, fa, pins⟩ := (SixBit.exact_origin_optimum _).mpr le_rfl
  obtain ⟨c, fc, _⟩ := (SixBit.uniform_held_optimum true _).mpr le_rfl
  have az : score a 0 = 0 := (pins 0 (by simp)).trans SixBit.target_zero
  have cz : score c 0 = originGap / 4 := (SixBit.forced_errors true c fc).1
  let t := b / (originGap / 4)
  have pos : 0 < originGap / 4 := div_pos SixBit.origin_gap.2 (by norm_num)
  have t0 : 0 ≤ t := div_nonneg hb pos.le
  have t1 : t ≤ 1 := (div_le_one pos).mpr hB
  have tb : t * (originGap / 4) = b := div_mul_cancel₀ _ pos.ne'
  refine ⟨mix t a c, ?_, ?_⟩
  · unfold score SixBit.Machine.score
    rw [run_mix]
    change (1 - t) * score a 0 + t * score c 0 = b
    rw [az, cz, mul_zero, zero_add, tb]
  · have h := uniform_mix t0 t1 fa fc
    convert h using 1
    linarith only [tb]

def Admits (b τ : ℝ) : Prop := ∃ w, Uniform (score w) τ ∧ |score w 0| ≤ b

theorem budget_optimum {b : ℝ} (hb : 0 ≤ b) (τ : ℝ) :
    Admits b τ ↔ max (originGap / 4) ((originGap - b) / 3) ≤ τ := by
  constructor
  · rintro ⟨w, fit, budget⟩
    have uniform := (SixBit.uniform_held_optimum true τ).mp ⟨w, fit, by simp [SixBit.ExactOn]⟩
    exact max_le uniform (by linarith [origin_floor fit, (abs_le.mp budget).2])
  · intro h
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
    by_cases small : b ≤ originGap / 4
    · obtain ⟨w, wz, fit⟩ := intermediate_attained hb small
      exact ⟨w, fun j => (fit j).trans h₂, by rw [wz, abs_of_nonneg hb]⟩
    · obtain ⟨w, fit, _⟩ := (SixBit.uniform_held_optimum true _).mpr le_rfl
      have hz : score w 0 = originGap / 4 := (SixBit.forced_errors true w fit).1
      exact ⟨w, fun j => (fit j).trans h₁, by
        rw [hz, abs_of_pos (div_pos SixBit.origin_gap.2 (by norm_num))]
        exact (le_of_not_ge small)⟩

theorem least_at_hundredth :
    0 < originGap - 3 / 100 ∧
    IsLeast {z : ℝ | ∃ w, Uniform (score w) (1 / 100) ∧ score w 0 = z} (originGap - 3 / 100) := by
  have h := SixBit.hundredth_between
  have pos : 0 < originGap - 3 / 100 := by linarith [h.2]
  obtain ⟨w, hz, fit⟩ := intermediate_attained pos.le (by linarith [h.1])
  refine ⟨pos, ⟨w, ?_, hz⟩, ?_⟩
  · convert fit using 1; ring
  · rintro _ ⟨v, hv, rfl⟩
    linarith only [origin_floor hv]

/-- Subtract the reference transition's charge from every transition at that layer. -/
def normalize (w : Reader.Charge Division.DigitState) : Reader.Charge Division.DigitState :=
  fun i s b => w i s b - w i Division.initial false

private theorem zero_step (i : ℕ) : machine.step i Division.initial false = Division.initial := by
  simp only [machine, register]
  split <;> rfl

private theorem normalized_run (w : Reader.Charge Division.DigitState) (i s xs) :
    Reader.run machine.step (normalize w) i s xs = Reader.run machine.step w i s xs -
      Reader.run machine.step w i Division.initial (List.replicate xs.length false) := by
  induction xs generalizing i s with
  | nil => simp [Reader.run]
  | cons b xs ih =>
    simp only [Reader.run, normalize, List.length_cons, List.replicate_succ, zero_step, ih]
    ring

private theorem residual_zeros (n : ℕ) : LastBit.residual (List.replicate n false) = 0 := by
  have addr : Reader.address (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ', Reader.address_snoc] using ih
  simp [LastBit.residual, addr, SquareCarry.edge, correction]

theorem normalize_zero_path (w : Reader.Charge Division.DigitState) (hz : score w 0 = 0) :
    (∀ j, score (normalize w) j = score w j) ∧
    ∀ n ≤ 6, Reader.run machine.step (normalize w) 0 Division.initial (List.replicate n false) =
      LastBit.residual (List.replicate n false) := by
  constructor
  · intro j
    unfold score SixBit.Machine.score
    rw [normalized_run]
    change _ - score w 0 = _
    rw [hz, sub_zero]
  · intro n _
    rw [normalized_run, List.length_replicate, sub_self, residual_zeros]

theorem all_zero_readings_optimum (τ : ℝ) :
    (∃ w, Uniform (score w) τ ∧ ∀ n ≤ 6,
      Reader.run machine.step w 0 machine.start (List.replicate n false) =
        LastBit.residual (List.replicate n false)) ↔ originGap / 3 ≤ τ := by
  constructor
  · rintro ⟨w, fit, zeros⟩
    apply (SixBit.exact_origin_optimum τ).mp
    refine ⟨w, fit, fun j hj => ?_⟩
    rw [Finset.mem_singleton.mp hj, SixBit.target_zero]
    exact (zeros 6 le_rfl).trans (residual_zeros 6)
  · intro h
    obtain ⟨w, fit, pins⟩ := (SixBit.exact_origin_optimum τ).mpr h
    obtain ⟨scores, zeros⟩ := normalize_zero_path w ((pins 0 (by simp)).trans SixBit.target_zero)
    exact ⟨normalize w, fun j => by rw [scores]; exact fit j, zeros⟩

end Landfall.OriginBudget
