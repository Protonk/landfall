import Arithmetic.CarryClock
import AfterRelease

/-! What can the receiver of the original two root-tied releases decide
about the proposed test on the addresses `1` and `001`? -/
namespace Landfall.BenfordReview

open AfterRelease
open DepartureMass (latest)
local notation "L" => Real.logb 2

/-- Change the advance on an incoming one at the third layer of the input. -/
noncomputable def thirdAdvance (z : ℝ) : Reader.Charge Bool := fun i s b =>
  if i = 2 ∧ b = true then z - LastBit.spacing i else charge i s b

private theorem release_depth (xs : List Bool) (i : ℕ) (s : Bool) {e : Release.Event Bool}
    (event : Release.scan latest gate i s xs = some e) : e.depth < 2 := by
  induction xs generalizing i s with
  | nil => simp [Release.scan] at event
  | cons b xs ih =>
    cases b with
    | false => exact ih (i + 1) false event
    | true =>
      by_cases armed : i < 2
      · have same : (⟨i, s, 3⟩ : Release.Event Bool) = e := by
          simpa [Release.scan, gate, armed] using event
        rw [← same]
        exact armed
      · apply ih (i + 1) (latest.step i s true)
        simpa [Release.scan, gate, armed] using event

/-- Equality includes the real length, promised horizon and absence of an issue. -/
theorem same_releases (z : ℝ) (xs : List Bool) :
    Release.run latest gate (thirdAdvance z) xs = Release.run latest gate charge xs := by
  simp only [Release.run_eq_scan]
  cases event : Release.scan latest gate 0 latest.start xs with
  | none => rfl
  | some e =>
    have before := (release_depth xs 0 latest.start event).ne
    simp [thirdAdvance, before]

/-- The two-tick equation uses the lifted estimates at physical marks 3/2 and 9/8.
The root estimate for these tables is zero. -/
def passesTwoTicks (w : Reader.Charge Bool) : Prop :=
  2 * Pulse.logEstimate latest w [true] = 1 + Pulse.logEstimate latest w [false, false, true]

theorem test_marks (w : Reader.Charge Bool) :
    Pulse.logEstimate latest w [] = 0 ∧ ReadingPair.mark [true] = 3/2 ∧
    ReadingPair.mark [false, false, true] = 9/8 ∧
    Release.run latest gate w [false, false, true] = none := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;>
    norm_num [Pulse.logEstimate, ReadingPair.mark, SquareCarry.edge, Reader.address,
      Reader.run, Bool.toNat]

private theorem factor_one : read4 (tickFactor 0 true) = L (3/2) := by
  rw [show tickFactor 0 true = (3/2 : ℚ)^4 by decide +kernel, read4,
    Rat.cast_pow, Real.logb_pow]
  push_cast
  ring

/-- The Lean release table was specified on its live transitions. Its literal
extension to the word `001` uses the same scale-four multiplier as on `01`. -/
theorem original_third_reading : Pulse.logEstimate latest charge [false, false, true] = d0 := by
  have factor : read4 (tickFactor 2 true) = d0 := by
    rw [show tickFactor 2 true = oldEnd/C0 by decide +kernel, decoded_old]
  norm_num [Pulse.logEstimate, ReadingPair.mark, SquareCarry.edge, Reader.address, Reader.run,
    DepartureMass.latest, charge, LastBit.spacing, show ∀ i, tickFactor i false = 1
      from fun _ => rfl, read4, Bool.toNat]
  exact factor

theorem third_readings (z : ℝ) :
    Pulse.logEstimate latest (thirdAdvance z) [true] = L (3/2) ∧
    Pulse.logEstimate latest (thirdAdvance z) [false, false, true] = z := by
  constructor <;>
    norm_num [Pulse.logEstimate, ReadingPair.mark, SquareCarry.edge, Reader.address, Reader.run,
      DepartureMass.latest, thirdAdvance, charge, LastBit.spacing,
      show ∀ i, tickFactor i false = 1 from fun _ => rfl, read4, Bool.toNat]
  exact factor_one

/-- Both tables give the receiver precisely the original outputs on every input.
With their cursors available they give opposite answers to the two-tick equation. -/
theorem indistinguishable_verdicts :
    ∃ yes no : Reader.Charge Bool,
      (∀ xs, Release.run latest gate yes xs = Release.run latest gate no xs) ∧
      passesTwoTicks yes ∧ ¬ passesTwoTicks no := by
  let exactThird := 2 * L (3/2) - 1
  refine ⟨thirdAdvance exactThird, thirdAdvance (L (3/2) / 4), fun xs =>
    (same_releases _ xs).trans (same_releases _ xs).symm, ?_, ?_⟩
  · rw [passesTwoTicks, (third_readings _).1, (third_readings _).2]
    dsimp [exactThird]
    ring
  · rw [passesTwoTicks, (third_readings _).1, (third_readings _).2]
    intro equal
    have irr := CarryClock.rational_factor (q := 3/2) (by norm_num) (by norm_num)
    apply irr.ne_rat (4/7)
    push_cast
    linarith

end Landfall.BenfordReview

#print axioms Landfall.BenfordReview.same_releases
#print axioms Landfall.BenfordReview.test_marks
#print axioms Landfall.BenfordReview.original_third_reading
#print axioms Landfall.BenfordReview.third_readings
#print axioms Landfall.BenfordReview.indistinguishable_verdicts
