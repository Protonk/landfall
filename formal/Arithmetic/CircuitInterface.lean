import Arithmetic.ChangeEvaluation
import Arithmetic.Continuation.ScaledAction

/-! One cut bit per gap of a completed head. The selector and the binary index
arrive after the mask. In this file `n` counts gaps, so the public digit sum is
`S = n + 1`, including the zero-gap case. -/

namespace Landfall.CircuitInterface

open ChangeEvaluation

private theorem digits_injective : Function.Injective digits := by
  intro xs ys eq
  obtain ⟨head, tail⟩ := List.cons.inj eq
  rw [← cuts_blocks xs, head, tail, cuts_blocks]

/-- Each pair of distinct masks disagrees on a legal, binary-encoded one-bit query. -/
theorem exists_query {n : ℕ} {x y : Fin n → Bool} (hne : x ≠ y) :
    ∃ e j, j.toNat < n + 3 ∧ answer x e j ≠ answer y e j := by
  by_contra! agree
  have same (e : Bool) : (scaled e (List.ofFn x)).val = (scaled e (List.ofFn y)).val := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n + 3
    · have fits : i < 2 ^ indexWidth n :=
        lt_of_le_of_lt (by omega : i ≤ n + 2) Nat.lt_log2_self
      exact agree e (BitVec.ofNatLT i fits) hi
    · rw [high_bit x e (by omega), high_bit y e (by omega)]
  have probe (e : Bool) :
      (ofDigits (digits (List.ofFn x))).apply (e.toNat / 2) =
      (ofDigits (digits (List.ofFn y))).apply (e.toNat / 2) := by
    have eq := congrArg (Nat.cast : ℕ → ℝ) (same e)
    simp only [scaled_eq, List.length_ofFn] at eq
    exact mul_left_cancel₀ (by positivity) eq
  apply hne
  apply List.ofFn_injective
  apply digits_injective
  apply ofDigits_injective
  exact (two_tests _ _).2 ⟨by simpa using probe false, by simpa using probe true⟩

theorem record_injective {n b : ℕ} (p : Handoff n b) (h : p.Correct) :
    Function.Injective p.send := by
  intro x y merge
  by_contra different
  obtain ⟨e, j, _, sep⟩ := exists_query different
  exact sep (by rw [← h x e j, merge, h])

theorem handoff_lower {n b : ℕ} (p : Handoff n b) (h : p.Correct) : n ≤ b := by
  have card := Fintype.card_le_of_injective p.send (record_injective p h)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa using card

theorem two_position_controls :
    (scaled false [false]).val = 4 ∧ (scaled false [true]).val = 4 ∧
    (scaled true [false]).val = 3 ∧ (scaled true [true]).val = 5 ∧
    answer (n := 1) (fun _ => false) true 2 = false ∧
    answer (n := 1) (fun _ => true) true 2 = true := by decide

end Landfall.CircuitInterface
