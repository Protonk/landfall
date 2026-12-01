import Arithmetic.Pulse
import Arithmetic.OriginBudget
import Arithmetic.SurrealCut

namespace Landfall.PulseControls

open Pulse

/-- An absolute estimate at the six-bit origin, in place of a difference of two estimates. -/
noncomputable def originEstimate (w : Reader.Charge Division.DigitState) :=
  logEstimate OriginBudget.machine w (SixBit.bits 0)

theorem origin_estimate_eq (w : Reader.Charge Division.DigitState) :
    originEstimate w = OriginBudget.score w 0 := by
  simp [originEstimate, logEstimate, ReadingPair.mark, SixBit.bits_address, SquareCarry.edge, OriginBudget.score, SixBit.Machine.score]

theorem origin_bounds {w} (fit : SixBit.Uniform (OriginBudget.score w) (1 / 100)) :
    1 / 128 < originEstimate w ∧ originEstimate w < 1 / 64 := by
  have cross : 2 ^ 121 * 760 ^ 3200 < 781 ^ 3200 := by decide +kernel
  have log := (powers_lt_iff 781 760 3200 121 (by decide) (by decide)).mp cross
  change 121 < 3200 * SixBit.originGap at log
  have upper := (abs_le.mp (fit 0)).2
  rw [SixBit.target_zero, sub_zero] at upper
  rw [origin_estimate_eq]
  constructor <;> linarith [OriginBudget.origin_floor fit]

section Squaring

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem at_one (k : ℕ) : word squareStep k (1 : K) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [word, squareStep, List.replicate_succ, ih]

/-- Every admissible weighting fails on the seventh pulse of this one fixed word. -/
theorem origin_words {w} (fit : SixBit.Uniform (OriginBudget.score w) (1 / 100)) :
    phaseWord 7 (originEstimate w) = [false, false, false, false, false, false, true] ∧
    word squareStep 7 (1 : ℝ) = List.replicate 7 false := by
  obtain ⟨lo, hi⟩ := origin_bounds fit
  refine ⟨phaseWord_of_interval (by constructor <;> linarith) _ _ rfl ?_, at_one 7⟩
  rw [show Reader.address [false, false, false, false, false, false, true] = 1 by decide, Nat.cast_one]
  constructor <;> linarith

/-- Positive and strictly smaller than every positive embedded real. -/
def PositiveInfinitesimal (ι : ℝ →+* K) (η : K) : Prop :=
  0 < η ∧ ∀ t : ℝ, 0 < t → η < ι t

private theorem tiny_of_le_three {ι : ℝ →+* K} {η d : K} (tiny : PositiveInfinitesimal ι η)
    (pos : 0 < d) (le : d ≤ 3 * η) : PositiveInfinitesimal ι d := by
  refine ⟨pos, fun t ht => ?_⟩
  have h := tiny.2 (t / 3) (by positivity)
  rw [map_div₀, map_ofNat] at h
  linarith

/-- Squaring at one plus a positive infinitesimal emits zero and again leaves one plus a
positive infinitesimal. The formula names the new excess. -/
theorem square_above_one {ι : ℝ →+* K} {e : K} (tiny : PositiveInfinitesimal ι e) :
    PositiveInfinitesimal ι (2 * e + e ^ 2) ∧ squareStep (1 + e) = (false, 1 + (2 * e + e ^ 2)) := by
  have ep := tiny.1
  have small : e < 1 := by simpa using tiny.2 1 zero_lt_one
  have sq : e ^ 2 ≤ e := by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr small.le)]
  have next := tiny_of_le_three tiny (d := 2 * e + e ^ 2) (by positivity) (by linarith)
  have gap : 2 * e + e ^ 2 < 1 := by simpa using next.2 1 zero_lt_one
  refine ⟨next, ?_⟩
  rw [squareStep, if_neg (by nlinarith : ¬2 ≤ (1 + e) ^ 2)]
  congr 1
  ring

theorem above_one_word {ι : ℝ →+* K} {e : K} (tiny : PositiveInfinitesimal ι e) (k : ℕ) :
    word squareStep k (1 + e) = List.replicate k false := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    obtain ⟨next, step⟩ := square_above_one tiny
    simp only [word, step, ih next, List.replicate_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem root_square (ι : ℝ →+* K) : (ι (Real.sqrt 2)) ^ 2 = 2 := by
  rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]

/-- At the first normalization the strict square excess becomes a positive infinitesimal at one. -/
theorem first_normalization (ι : ℝ →+* K) (order : StrictMono ι) (η : K) (tiny : PositiveInfinitesimal ι η) :
    let x := ι (Real.sqrt 2) + η
    x ∈ Set.Ico 1 2 ∧ PositiveInfinitesimal ι (x ^ 2 / 2 - 1) ∧ squareStep x = (true, x ^ 2 / 2) := by
  let r := ι (Real.sqrt 2)
  have ltTwo : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have lo : (1 : K) ≤ r := by simpa [r] using order.monotone (show (1 : ℝ) ≤ Real.sqrt 2 by norm_num)
  have hi : r < 2 := by simpa only [map_ofNat] using order ltTwo
  have room := tiny.2 (2 - Real.sqrt 2) (sub_pos.mpr ltTwo)
  rw [map_sub, map_ofNat] at room
  have hη := tiny.1
  have small : η < 1 := by simpa using tiny.2 1 zero_lt_one
  have sqsmall : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr small.le)]
  have rootEq : r ^ 2 = 2 := root_square ι
  have crosses := (SurrealCut.infinitesimal_square ι order η hη tiny.2).2
  change 2 < (r + η) ^ 2 at crosses
  change η < 2 - r at room
  change r + η ∈ Set.Ico 1 2 ∧ PositiveInfinitesimal ι ((r + η) ^ 2 / 2 - 1) ∧ _
  refine ⟨⟨by linarith, by linarith⟩, tiny_of_le_three tiny (by linarith) ?_, if_pos crosses.le⟩
  nlinarith [mul_le_mul_of_nonneg_right hi.le hη.le]

/-- A single fixed infinitesimal survives every standard finite horizon, even though the
exact square comparison at the original mark separates the candidates. -/
theorem infinitesimal_carries (ι : ℝ →+* K) (order : StrictMono ι) (η : K)
    (pos : 0 < η) (small : ∀ t : ℝ, 0 < t → η < ι t) :
    (ι (Real.sqrt 2)) ^ 2 = 2 ∧ 2 < (ι (Real.sqrt 2) + η) ^ 2 ∧
    ∀ k : ℕ, word squareStep (k + 1) (ι (Real.sqrt 2)) = true :: List.replicate k false ∧
      word squareStep (k + 1) (ι (Real.sqrt 2) + η) = true :: List.replicate k false := by
  have rootEq := root_square ι
  have step : squareStep (ι (Real.sqrt 2)) = (true, 1) := by norm_num [squareStep, rootEq]
  obtain ⟨_, excess, first⟩ := first_normalization ι order η ⟨pos, small⟩
  refine ⟨rootEq, (SurrealCut.infinitesimal_square ι order η pos small).2, fun k => ?_⟩
  have tail := above_one_word excess k
  rw [add_sub_cancel] at tail
  simp only [word, step, first, at_one, tail, and_self]

end Squaring
end Landfall.PulseControls
