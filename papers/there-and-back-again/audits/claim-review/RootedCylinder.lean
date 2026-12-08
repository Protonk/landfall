import Arithmetic.CarryClock

namespace RootedCylinder
open Landfall.CarryClock

/-- The included left edge of the free G–H–H parameter interval is never a
position on the fifths walk from 1. Clearing denominators would equate an
even integer to an odd one. -/
theorem root_ne_four_thirds (n : ℕ) : orbit (3 / 2) n ≠ 4 / 3 := by
  intro at_edge
  have power := orbit_pow (3 / 2 : ℝ) n
  rw [at_edge, div_pow] at power
  have nonzero : (2 : ℝ) ^ n ≠ 0 := by positivity
  have cleared : (4 / 3 : ℝ) * 2 ^ turns (3 / 2) n * 2 ^ n = 3 ^ n :=
    (eq_div_iff nonzero).mp power
  have real_eq : (4 : ℝ) * 2 ^ turns (3 / 2) n * 2 ^ n = 3 ^ n * 3 := by linarith
  have nat_eq : 4 * 2 ^ turns (3 / 2) n * 2 ^ n = 3 ^ n * 3 := by exact_mod_cast real_eq
  have even : Even (4 * 2 ^ turns (3 / 2) n * 2 ^ n : ℕ) :=
    ((by decide : Even (4 : ℕ)).mul_right _).mul_right _
  rw [nat_eq] at even
  have odd : Odd (3 ^ n * 3 : ℕ) := (by decide : Odd (3 : ℕ)).pow.mul (by decide : Odd (3 : ℕ))
  obtain ⟨_, _⟩ := odd
  obtain ⟨_, _⟩ := even
  omega

#print axioms root_ne_four_thirds

end RootedCylinder
