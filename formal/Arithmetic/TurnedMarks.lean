import Arithmetic.TwoOrders

namespace Landfall.TurnedMarks

open SixBit (Address bits)
open TwoOrders

/-- The initial endpoint of the oriented depth-d horocyclic edge of cell k. -/
noncomputable def mark (d k : ℕ) : ℂ := ⟨k / (2 : ℝ) ^ d, 1 / (2 : ℝ) ^ d⟩

/-- The Möbius transformation with matrix ((0,-1),(1,0)). -/
noncomputable def turn (z : ℂ) : ℂ := -z⁻¹

theorem turn_coordinate (z : ℂ) (hy : 0 < z.im) :
    0 < (turn z).im ∧ -(turn z).re / (turn z).im = z.re / z.im := by
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr (by
    intro zero
    simp [zero] at hy)
  simp only [turn, Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im, neg_div,
    neg_neg]
  exact ⟨div_pos hy hn, div_div_div_cancel_right₀ hn.ne' _ _⟩

noncomputable def turnedIndex (w : ℂ) := ⌊-w.re / w.im⌋₊

theorem turn_mark_index (d k : ℕ) : turnedIndex (turn (mark d k)) = k := by
  have hy : 0 < (mark d k).im := by dsimp [mark]; positivity
  rw [turnedIndex, (turn_coordinate _ hy).2]
  change ⌊((k : ℝ) / 2 ^ d) / (1 / 2 ^ d)⌋₊ = k
  rw [div_div_div_cancel_right₀ (by positivity), div_one, Nat.floor_natCast]

/-- The two marked edges come from actual prefixes of the same six-step descent. -/
noncomputable def turnedMark (j : Address) (lastPort : Bool) : ℂ :=
  let d := if lastPort then 6 else 1
  turn (mark d (Reader.address ((bits j).take d)))

noncomputable def readBit (w : ℂ) := (turnedIndex w).testBit 0

theorem readBit_turnedMark (j : Address) (which : Bool) :
    readBit (turnedMark j which) = markedBit which j := by
  unfold readBit turnedMark
  rw [turn_mark_index]
  cases which <;> revert j <;> decide

/-- The two bits can be compared from the turned marks when both marks are known to come from one run. -/
noncomputable def compareMarks (marks : Bool → ℂ) : Bool :=
  readBit (marks false) == readBit (marks true)

theorem rereads_event (j : Address) : compareMarks (turnedMark j) = event j := by
  simp [compareMarks, readBit_turnedMark, markedBit, event]

/-- A run identifier with the verdict on the event for that run. -/
structure VerdictRecord (ι : Type*) where
  runId : ι
  verdict : Bool

def fromRegister {ι : Type*} (runId : ι) (j : Address) : VerdictRecord ι :=
  ⟨runId, verdict .forward j⟩

/-- The record written from the register equals the record computed from the turned marks. -/
theorem fromRegister_eq_compareMarks {ι : Type*} (runId : ι) (j : Address) :
    fromRegister runId j = ⟨runId, compareMarks (turnedMark j)⟩ := by
  simp only [fromRegister, verdict_eq_event, rereads_event]

/-- Matching run identifiers and weights suffices. The receiver's input per identifier is only
    the verdict record. With normalized nonnegative weights each sum is an event probability. -/
theorem matched_probability {ι κ : Type*} [Fintype ι] [Fintype κ] (matchId : ι ≃ κ)
    (weight : ι → ℝ) (laterWeight : κ → ℝ) (words : ι → Address) (received : κ → VerdictRecord ι)
    (weights : ∀ s, laterWeight (matchId s) = weight s)
    (records : ∀ s, received (matchId s) = fromRegister s (words s)) :
    (∑ t, laterWeight t * indicator (received t).verdict) =
      ∑ s, weight s * indicator (event (words s)) := by
  rw [← matchId.sum_comp (fun t => laterWeight t * indicator (received t).verdict)]
  simp only [weights, records, fromRegister, verdict_eq_event]

noncomputable def turnedProbability (source : Bool → Address) : ℝ :=
  mean source (fun j => indicator (compareMarks (turnedMark j)))

theorem turned_probabilities : turnedProbability P = 1 ∧ turnedProbability Q = 0 := by
  simpa only [turnedProbability, rereads_event, verdict_eq_event] using verdict_probabilities .forward

/-- Each wire reports its own bit law. Run identifiers and mark coordinates are withheld.
    The pair of bits from one identified run would decide the event on that run. -/
noncomputable def wireReport (source : Bool → Address) (which value : Bool) : ℝ :=
  mean source (fun j => indicator (readBit (turnedMark j which) == value))

theorem same_wire_reports : wireReport P = wireReport Q := by
  funext which value
  simp only [wireReport, readBit_turnedMark]
  exact (wire_marginals which value).1.trans (wire_marginals which value).2.symm

theorem wire_reports_insufficient : ¬ ∃ f : (Bool → Bool → ℝ) → ℝ,
    f (wireReport P) = turnedProbability P ∧ f (wireReport Q) = turnedProbability Q := by
  rintro ⟨f, hp, hq⟩
  rw [same_wire_reports, turned_probabilities.1] at hp
  rw [turned_probabilities.2] at hq
  linarith

end Landfall.TurnedMarks
