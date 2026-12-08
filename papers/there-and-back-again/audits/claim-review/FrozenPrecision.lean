import Arithmetic.HalvingBookmarks

namespace FrozenPrecision
open Landfall.HalvingBookmarks Landfall.BookmarkReceiver Landfall.MovePassage

/-- Select after seven reports. Continue updating the native enclosure, keeping
the ratio and the log cell exactly as they were at selection. -/
def freezeAt (k : ℕ) : Pair :=
  { bookmark (openingAt 17 7) with opening := openingAt 17 (7 + k) }

theorem frozen_precision_stalls (k : ℕ) : (freezeAt k).verdict = .undecided := by
  have opening : Halves 17 := by decide +kernel
  have edges : (bookmark (openingAt 17 7)).logSpan = ⟨5 / 256, 6 / 256⟩ := by decide +kernel
  have ratio : (bookmark (openingAt 17 7)).b = 531441 / 524288 := by decide +kernel
  have inside :
      (5 / 256 : ℚ) < |(531441 / 524288 : ℚ) - 1| * endpoint 17 0 ∧
      |(531441 / 524288 : ℚ) - 1| * endpoint 17 0 < 6 / 256 := by decide +kernel
  obtain ⟨_, _, left, right, _, _⟩ := opening_spec opening (7 + k)
  apply (Pair.undecided_iff _).mpr
  simp only [freezeAt, edges, ratio]
  have positive : 0 < |(531441 / 524288 : ℚ) - 1| := by norm_num
  exact ⟨inside.1.trans (mul_lt_mul_of_pos_left right positive),
    (mul_le_mul_of_nonneg_left left positive.le).trans_lt inside.2⟩

example : Halves 29 ∧ moveAt 17 7 = 29 ∧
    (List.range 7).map (fun i => report (moveAt 17 i)) = [.G, .H, .H, .G, .H, .H, .H] := by
  decide +kernel

/-- Selecting at join exercises the zero-report convention. -/
example : (bookmark start).verdict = .second := by decide +kernel

#print axioms frozen_precision_stalls

end FrozenPrecision
