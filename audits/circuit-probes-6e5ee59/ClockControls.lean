import Arithmetic.CircuitInterface

/-! The heads and readings used by `clock_comparison.py`. From `formal/` run
`lake env lean -DwarningAsError=true ../audits/circuit-probes-6e5ee59/ClockControls.lean`. -/

namespace Landfall.ClockControls

open CircuitInterface

/-- Digit sum three. The masks `00` and `01` are the heads (3) and (2,1). Both empty
readings are 4, the digit-2 readings are 3 and 5, and bit 2 separates them. -/
theorem three_position_pair :
    digits [false, false] = [3] ∧ digits [false, true] = [2, 1] ∧
    (scaled false [false, false]).val = 4 ∧ (scaled false [false, true]).val = 4 ∧
    (scaled true [false, false]).val = 3 ∧ (scaled true [false, true]).val = 5 ∧
    answer ![false, false] true 2 = false ∧ answer ![false, true] true 2 = true := by decide

/-- The two mirror heads (1,2) and (1,1,1) share the empty reading 12. -/
theorem three_position_mirrors :
    digits [true, false] = [1, 2] ∧ digits [true, true] = [1, 1, 1] ∧
    (scaled false [true, false]).val = 12 ∧ (scaled false [true, true]).val = 12 ∧
    (scaled true [true, false]).val = 13 ∧ (scaled true [true, true]).val = 11 := by decide

/-- Digit sum two. The masks `0` and `1` are the heads (2) and (1,1) of the control. -/
theorem two_position_heads : digits [false] = [2] ∧ digits [true] = [1, 1] := by decide

end Landfall.ClockControls

#print axioms Landfall.ClockControls.three_position_pair
#print axioms Landfall.ClockControls.three_position_mirrors
#print axioms Landfall.ClockControls.two_position_heads
