import Arithmetic.ThreeMoveReplay

namespace ReplayCounter
open Landfall.ThreeMoveReplay Landfall.CarryClock

theorem keeping_the_earlier_mark (f : ℝ → ℝ) (fits : Fits f) (earlier : f (9/8) = 4) :
    f (orbit (3/2) 7) < 4 := by
  rw [← earlier]
  apply fits.increasing <;> norm_num [Set.mem_Icc, orbit, step, carry]

theorem half_space_drawing :
    ∃ f, Fits f ∧ f (orbit (3/2) 7) = 5/2 ∧ f (orbit (3/2) 8) = 33/2 ∧
      (payments f).reverseAfterFirst = -13 ∧ (payments f).reverseAfterSecond = 15 := by
  obtain ⟨f, fits, halving, silent, values⟩ := rooted_realization (5/2) (by norm_num) (by norm_num)
  refine ⟨f, fits, halving, silent.trans (by norm_num), ?_, ?_⟩
  all_goals rw [values]; norm_num [Payments.reverseAfterFirst, Payments.reverseAfterSecond]

-- Lift the same drawing in half-spaces. Count whole notches in (start, finish].
theorem half_space_drawing_clicks :
    let clicks (start finish : ℕ) := finish / 2 - start / 2
    (clicks 24 53, clicks 53 81, clicks 81 108) = (14, 14, 14) := by decide

theorem reversing_only_at_G :
    let s : Payments := ⟨14, 15, 13⟩
    s.total = 42 ∧ s.reverseAfterFirst = -14 ∧ s.alternating = 12 ∧ ¬ s.allPay 14 := by
  norm_num [Payments.total, Payments.reverseAfterFirst, Payments.alternating, Payments.allPay]

theorem dark_lamp_opposite_shortfalls :
    (∃ f, Fits f ∧ payments f = ⟨13, 14, 15⟩ ∧ (payments f).reverseAfterFirst = -16) ∧
    (∃ f, Fits f ∧ payments f = ⟨15, 14, 13⟩ ∧ (payments f).reverseAfterFirst = -12) := by
  constructor
  · obtain ⟨f, fits, _, _, row⟩ := rooted_realization 1 (by norm_num) (by norm_num)
    refine ⟨f, fits, ?_, ?_⟩ <;> rw [row] <;> norm_num [Payments.reverseAfterFirst]
  · obtain ⟨f, fits, row⟩ := same_record_opposite_verdicts.2
    exact ⟨f, fits, row, by rw [row]; norm_num [Payments.reverseAfterFirst]⟩

theorem short_move_of_G_reading (s : Payments) (p : ℝ)
    (total : s.total = 3 * p) (counter : s.alternating = p) :
    (s.reverseAfterFirst < -p ↔ s.first < p) ∧ (-p < s.reverseAfterFirst ↔ s.last < p) := by
  obtain ⟨middle, outer⟩ := (alternating_record_iff s p).mp ⟨total, counter⟩
  unfold Payments.reverseAfterFirst
  constructor <;> constructor <;> intro h <;> linarith

/-- Dido's verdict on the one public record specified by Fits, before the lamp replay. -/
theorem board_must_wait (verdict : Option Bool)
    (sound : ∀ f, Fits f → match verdict with
      | none => True
      | some true => (payments f).allPay 14
      | some false => ¬ (payments f).allPay 14) : verdict = none := by
  obtain ⟨⟨f, hf, equal⟩, ⟨g, hg, unequal⟩⟩ := same_record_opposite_verdicts
  have yes := sound f hf
  have no := sound g hg
  rw [equal] at yes
  rw [unequal] at no
  cases verdict with
  | none => rfl
  | some b =>
    cases b with
    | false => norm_num [Payments.allPay] at yes
    | true => norm_num [Payments.allPay] at no

end ReplayCounter
