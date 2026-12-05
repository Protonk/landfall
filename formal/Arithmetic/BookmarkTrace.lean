import Arithmetic.HalvingBookmarks

/-! A handoff with two fixed bookmarks and a fourth report. The two rooted
histories at the end are witnesses for the verifier. -/
namespace Landfall.BookmarkTrace

open BookmarkReceiver HalvingBookmarks MovePassage

theorem hg_bounds :
    start.hear .H = ⟨9 / 8, 1, 4 / 3⟩ ∧ (start.hear .H).hear .G = ⟨27 / 32, 32 / 27, 4 / 3⟩ := by
  decide +kernel

/-- The public state handed to the successor, in first/second selection order. -/
def saved : Handoff String :=
  ⟨"opening", "GHH closing", ⟨⟨243 / 256, 4 / 3, 3 / 2⟩, 243 / 256, ⟨19 / 256, 5 / 64⟩⟩⟩

def selectAfterGHH : Handoff String :=
  ⟨"opening", "GHH closing", bookmark ([Tag.G, .H, .H].foldl Opening.hear start)⟩

theorem worked_handoff :
    selectAfterGHH = saved ∧ saved.winner = none ∧
    saved.hear .H = selectAfterGHH.hear .H ∧
    (saved.hear .H).calculation = ⟨⟨2187 / 2048, 4 / 3, 1024 / 729⟩, 243 / 256, ⟨19 / 256, 39 / 512⟩⟩ ∧
    (saved.hear .H).winner = some "opening" := by
  decide +kernel

/-- The final strict upper bound on the original x suffices even with this
coarser rational cut for the logarithm. -/
theorem fourth_certificate {x : ℝ} (upper : x < 1024 / 729) :
    x - 243 / 256 * x < 52 / 729 ∧ (52 / 729 : ℝ) < 1 / 14 ∧
      (1 / 14 : ℝ) < Real.logb 2 (256 / 243) := by
  have powers := (Pulse.powers_lt_iff 256 243 14 1 (by decide) (by decide)).mp (by decide)
  norm_num at powers
  exact ⟨by linarith, by norm_num, by linarith⟩

/-- Only the verifier can look up reports and coordinates from a root tick. -/
def publicPrefix (first count : ℕ) : List Tag :=
  (List.range count).map fun i => report (moveAt first i)

/-- Two genuine rooted openings agree on GHH. With the same bookmark choices
their correct answers already differ at that prefix. -/
theorem opposite_histories :
    Halves 10 ∧ Halves 41 ∧ publicPrefix 10 4 = [.G, .H, .H, .H] ∧
    publicPrefix 41 3 = [.G, .H, .H] ∧
    pairAt 10 3 0 = saved.calculation ∧ pairAt 41 3 0 = saved.calculation ∧
    correction (endpoint 10 3) < correction (endpoint 10 0) ∧
    correction (endpoint 41 0) < correction (endpoint 41 3) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have sound := verdict_sound (first := 10) (j := 3) (by decide +kernel) (by decide) 1
    rwa [show (pairAt 10 3 1).verdict = .first by decide +kernel] at sound
  · let b : ℚ := 243 / 256
    let x := endpoint 41 0
    have pos : 0 < x := by decide +kernel
    have pair : b * x = endpoint 41 3 := by decide +kernel
    have ratio : orderedRatio b = 256 / 243 := by decide +kernel
    have affine : (7 / 93 : ℚ) < |b - 1| * x := by decide +kernel
    have cut := lt_of_not_ge (mt (above_iff (r := 256 / 243) (t := 7 / 93)
      (by norm_num) (by norm_num)).mpr (by decide +kernel))
    have diff := signed_difference (b := b) pos (by decide +kernel)
    simp only [if_pos (show b < 1 by decide +kernel), pair, ratio] at diff
    have compare := cut.trans ((Rat.cast_lt (K := ℝ)).mpr affine)
    linarith

/-- At report four, H decides the pair with the eight-bit log cell saved at handoff. -/
theorem fourth_report_with_saved_log :
    let p := saved.calculation
    let next := { p with opening := p.opening.hear .H }
    |p.b - 1| * next.opening.hi = 52 / 729 ∧
      (52 / 729 : ℚ) < p.logSpan.lo ∧ p.logSpan.lo = 19 / 256 ∧
      (p.logSpan.lo : ℝ) ≤ Real.logb 2 (orderedRatio p.b : ℝ) ∧ next.verdict = .first := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  let r := orderedRatio saved.calculation.b
  have cell : saved.calculation.logSpan = logCell r 8 := by decide +kernel
  rw [cell]
  exact (logCell_spec (r := r) ⟨by decide +kernel, by decide +kernel⟩ 8).2.1

end Landfall.BookmarkTrace
