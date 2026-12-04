import Mathlib.Data.List.Basic

/-! The Boolean values in a shared prefix scan. Pair adjacent inputs, recurse on
pair totals, then use the prefix before each pair to fill its middle position. -/

namespace Landfall.ParityScan

private def totals : List Bool → List Bool
  | a :: b :: xs => (a ^^ b) :: totals xs
  | [] => []
  | [a] => [a]

private theorem totals_length_le (xs : List Bool) : (totals xs).length ≤ xs.length := by
  induction xs using totals.induct with
  | case1 a b xs ih => simp only [totals, List.length_cons]; omega
  | case2 => simp [totals]
  | case3 => simp [totals]

private def fill : List Bool → List Bool → List Bool
  | a :: _ :: xs, p :: ps => p :: (p ^^ a) :: fill xs ps
  | _, ps => ps

private theorem fill_scanl (xs : List Bool) (p : Bool) :
    fill xs ((totals xs).scanl Bool.xor p) = xs.scanl Bool.xor p := by
  induction xs using totals.induct generalizing p with
  | case1 a b xs ih => simp [totals, List.scanl_cons, fill, ih]
  | case2 => simp [totals, fill]
  | case3 => simp [totals, fill]

/-- All prefix parities in order, including the initial zero and the full parity. -/
def balanced : (xs : List Bool) → List Bool
  | [] => [false]
  | [a] => [false, a]
  | a :: b :: xs => fill (a :: b :: xs) (balanced ((a ^^ b) :: totals xs))
termination_by xs => xs.length
decreasing_by have := totals_length_le xs; simp only [List.length_cons]; omega

theorem balanced_eq_scanl (xs : List Bool) : balanced xs = xs.scanl Bool.xor false := by
  induction xs using balanced.induct with
  | case1 => simp [balanced]
  | case2 a => simp [balanced, List.scanl_cons]
  | case3 a b xs ih =>
    rw [balanced, ih]
    exact fill_scanl (a :: b :: xs) false

end Landfall.ParityScan
