import Arithmetic.TwoOrders

namespace Landfall.FrameReceipt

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
noncomputable def arrivingMarks (j : Address) (lastPort : Bool) : ℂ :=
  let d := if lastPort then 6 else 1
  turn (mark d (Reader.address ((bits j).take d)))

noncomputable def readPort (w : ℂ) := (turnedIndex w).testBit 0

theorem transported_port (j : Address) (which : Bool) :
    readPort (arrivingMarks j which) = port which j := by
  unfold readPort arrivingMarks
  rw [turn_mark_index]
  cases which <;> revert j <;> decide

/-- A geometric rereading can compare the two ports if their common passage is identified. -/
noncomputable def compareMarks (marks : Bool → ℂ) : Bool :=
  readPort (marks false) == readPort (marks true)

theorem rereads_event (j : Address) : compareMarks (arrivingMarks j) = event j := by
  simp [compareMarks, transported_port, port, event]

structure Ticket (ι : Type*) where
  serial : ι
  due : Bool

def issue {ι : Type*} (serial : ι) (j : Address) : Ticket ι :=
  ⟨serial, receipt .forward j⟩

/-- The issued record is exactly the record obtained by rereading the moved marks. -/
theorem honor {ι : Type*} (serial : ι) (j : Address) :
    issue serial j = ⟨serial, compareMarks (arrivingMarks j)⟩ := by
  simp only [issue, reads_event, rereads_event]

/-- Matching the weighted ticket population suffices. The receiver's input per serial is
    only the issued ticket. With normalized nonnegative weights each sum is an event mass. -/
theorem matched_price {ι κ : Type*} [Fintype ι] [Fintype κ] (matchId : ι ≃ κ)
    (weight : ι → ℝ) (laterWeight : κ → ℝ) (words : ι → Address) (received : κ → Ticket ι)
    (weights : ∀ s, laterWeight (matchId s) = weight s)
    (delivery : ∀ s, received (matchId s) = issue s (words s)) :
    (∑ t, laterWeight t * payout (received t).due) =
      ∑ s, weight s * payout (event (words s)) := by
  rw [← matchId.sum_comp (fun t => laterWeight t * payout (received t).due)]
  simp only [weights, delivery, issue, reads_event]

noncomputable def price (source : Bool → Address) : ℝ :=
  mean source (fun j => payout (compareMarks (arrivingMarks j)))

theorem turned_masses : price P = 1 ∧ price Q = 0 := by
  simpa only [price, rereads_event, reads_event] using receipt_masses .forward

/-- Each wire publishes its own bit law. Voyage identifiers and mark coordinates stay
    at the detectors. A synchronised pair on one voyage would disclose the event. -/
noncomputable def wireReport (source : Bool → Address) (which value : Bool) : ℝ :=
  mean source (fun j => payout (readPort (arrivingMarks j which) == value))

theorem same_wire_reports : wireReport P = wireReport Q := by
  funext which value
  simp only [wireReport, transported_port]
  exact (wire_marginals which value).1.trans (wire_marginals which value).2.symm

theorem no_wire_price : ¬ ∃ quote : (Bool → Bool → ℝ) → ℝ,
    quote (wireReport P) = price P ∧ quote (wireReport Q) = price Q := by
  rintro ⟨quote, hp, hq⟩
  rw [same_wire_reports, turned_masses.1] at hp
  rw [turned_masses.2] at hq
  linarith

end Landfall.FrameReceipt
