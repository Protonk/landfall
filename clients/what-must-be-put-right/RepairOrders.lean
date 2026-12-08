import Arithmetic.ChangeEvaluation
import Arithmetic.Continuation.ScaledAction

namespace RepairOrders
open Landfall.ChangeEvaluation Landfall.CircuitInterface

/-- For a fixed order, a writer sees only the record. Its action must be
available there and succeed on each history that produces that record. -/
def WorksAt {H R A : Type*} (observe : H → R) (r : R)
    (available : A → Prop) (right : H → A → Prop) (write : R → A) : Prop :=
  available (write r) ∧ ∀ h, observe h = r → right h (write (observe h))

theorem common_repair_iff {H R A : Type*} (observe : H → R) (r : R)
    (available : A → Prop) (right : H → A → Prop) :
    (∃ write, WorksAt observe r available right write) ↔
      ∃ a, available a ∧ ∀ h, observe h = r → right h a := by
  constructor
  · rintro ⟨write, can, correct⟩
    exact ⟨write r, can, fun h same => same ▸ correct h same⟩
  · rintro ⟨a, can, correct⟩
    exact ⟨fun _ => a, can, correct⟩

/-- At S = 2 the private gap encodes [2] or [1,1]. The slip gives the
stopped integer in eighths. The appended 2, copied line and notice are public. -/
def stopped (gap : Bool) : ℕ := (scaled false [gap]).val
def continued (gap : Bool) : ℚ := ((scaled true [gap]).val : ℚ) / 8

theorem ledger_values : (stopped false = 4 ∧ stopped true = 4) ∧
    (continued false = 3/8 ∧ continued true = 5/8) := by
  norm_num [stopped, continued, scaled]

theorem no_exact_value :
    ¬ ∃ write, WorksAt stopped 4 (fun _ : ℚ => True)
      (fun h a => a = continued h) write := by
  intro trial
  obtain ⟨a, _, correct⟩ := (common_repair_iff _ _ _ _).mp trial
  have left : a = continued false := correct false rfl
  have right : a = continued true := correct true rfl
  linarith [ledger_values.2.1, ledger_values.2.2]

theorem magnitude_one_eighth :
    WorksAt stopped 4 (fun _ : ℚ => True)
      (fun h a => a = |continued h - (stopped h : ℚ) / 8|) (fun _ => 1/8) := by
  refine ⟨trivial, fun gap _ => ?_⟩
  cases gap <;> norm_num [continued, stopped, scaled]

/-- Any prefix and its two terminal spellings exhaust this stopped value.
The paper gives a way of finding that prefix from the value itself. -/
theorem terminal_pair (p : List ℕ+) (a : ℕ+) (h : List ℕ+) :
    (ofDigits h).origin = (ofDigits (p ++ [a+1])).origin ↔
      h = p ++ [a+1] ∨ h = p ++ [a, 1] := by
  have atZero := split_terminal a 0
  simp only [neg_zero, Action.apply, mul_zero, add_zero] at atZero
  have meet : (ofDigits (p ++ [a, 1])).origin = (ofDigits (p ++ [a+1])).origin := by
    simp only [ofDigits_append, Action.compose, atZero]
  have flip : (ofDigits (p ++ [a, 1])).reversed = !(ofDigits (p ++ [a+1])).reversed := by
    simp [ofDigits_append, ofDigits, digit, Action.compose, identity]
  constructor
  · intro same
    by_cases dir : (ofDigits h).reversed = (ofDigits (p ++ [a+1])).reversed
    · exact Or.inl (ofDigits_injective (same_action_iff.mpr ⟨same, dir⟩))
    · apply Or.inr
      apply ofDigits_injective
      refine same_action_iff.mpr ⟨same.trans meet.symm, ?_⟩
      rw [flip]
      exact Bool.eq_not_of_ne dir
  · rintro (rfl | rfl)
    · rfl
    · exact meet

end RepairOrders
