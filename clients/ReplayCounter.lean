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

end ReplayCounter
