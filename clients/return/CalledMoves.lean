import Arithmetic.DenseReturns

open Landfall Landfall.CarryClock Landfall.ConsecutiveCopies Landfall.MovePassage

local notation "m" => (3 / 2 : ℝ)

/-- The contact lists witness the private timing. Only their conjunction and
the ordinary return record enter the public acceptance test. -/
theorem paid_on_called_move {f : ℝ → ℝ} (rooted : Rooted f)
    {n : ℕ} {tag : Tag} (gap : HalvingGap n tag)
    {contacts : Fin tag.moves → List Unit}
    (armed : ArmedFromEachMark f (n + 1) contacts)
    (accepted : (returnRecord f n tag).Settles (allReached contacts))
    (k : Fin tag.moves) :
    stride f m (orbit m (n + 1 + k)) = firstPiece f :=
  exact_of_settled_return rooted ⟨gap, contacts, armed, accepted⟩ k

theorem alternate_of_bounds {f : ℝ → ℝ} (rooted : Rooted f)
    (mono : MonotoneOn f (Set.Ico 1 2)) (piece : firstPiece f ∈ Set.Ioo 0 1)
    {first : ℕ} (start : 0 < first)
    (reports : ∀ n j : ℕ, carry m (orbit m n) = 1 → turns m (n+1) = first+2*j →
      ∃ tag, HalvingGap n tag ∧ (returnRecord f n tag).SpanExact ∧
        ∀ k : Fin tag.moves, firstPiece f ≤ stride f m (orbit m (n+1+k))) :
    firstPiece f = Real.logb 2 m ∧ Set.EqOn f (Real.logb 2) (Set.Ico 1 2) := by
  apply DenseReturns.alternate_calls_force_reading rooted mono start
  intro n j half count
  obtain ⟨tag, gap, total, lower⟩ := reports n j half count
  let contacts := fun k : Fin tag.moves => moveStrikes f (n+1+k)
  refine ⟨tag, gap, contacts, fun k => ⟨forward_lift rooted mono _, rfl⟩, total, ?_⟩
  exact (allReached_iff contacts).mpr fun k => (move_reached_iff piece _).mpr (lower k)
