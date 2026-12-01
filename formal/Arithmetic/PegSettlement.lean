import Arithmetic.PegLaw
import Arithmetic.Splice

namespace Landfall.PegSettlement

open PegLaw

/-- Each fair draw selects one of two antipodal cells. -/
def fourCell (odd coin : Bool) : Cell 1 :=
  if odd then (if coin then 3 else 1) else (if coin then 2 else 0)

noncomputable def fourPhase (odd coin : Bool) := Registered.peg 2 (fourCell odd coin)

theorem four_cell_masses (odd : Bool) (k : Cell 1) :
    cellMass 1 (fun _ : Bool => 1/2) (fourPhase odd) k =
      if k.val % 2 = odd.toNat then 1/2 else 0 := by
  simp only [cellMass, Suffix.finiteLaw, Fintype.sum_bool, fourPhase, cell_at_peg, Set.mem_singleton_iff]
  cases odd <;> fin_cases k <;> norm_num [fourCell, Fin.ext_iff]

theorem four_single_prices (odd : Bool) (peg : Cell 1) :
    price (fun _ : Bool => 1/2) (fun i => answer peg (fourPhase odd i)) = 1/2 := by
  obtain ⟨j, rfl⟩ := (challenge_involutive 1).surjective peg
  simp only [price, Fintype.sum_bool, answer_window, fourPhase, cell_at_peg]
  cases odd <;> fin_cases j <;> norm_num +decide [window, fourCell]

/-- The two coins are independent. Each ordered pair of voyages has weight one quarter. -/
theorem four_independent (odd : Bool) (j : Cell 1) :
    price (fun _ : Bool × Bool => 1/4) (fun pair =>
      answer (challenge j) (fourPhase odd pair.1) && !answer (challenge (j+1)) (fourPhase odd pair.2)) = 1/4 := by
  simp only [price, Fintype.sum_prod_type, Fintype.sum_bool, answer_window, fourPhase, cell_at_peg]
  cases odd <;> fin_cases j <;> norm_num +decide [window, fourCell]

theorem four_bound_prices :
    price (fun _ : Bool => 1/2) (fun i => compound (0 : Cell 1) (fourPhase false i)) = 1/2 ∧
    price (fun _ : Bool => 1/2) (fun i => compound (0 : Cell 1) (fourPhase true i)) = 0 := by
  simp only [compound_price, four_cell_masses]
  norm_num

/-- Separate voyage slots. The settlement can repeat a named route and receive the same
    numerical contract as a calibration while remaining a subsequent passage. -/
inductive Passage where
  | calibrationB | calibrationA | settlement

noncomputable def releases (laterB : Bool) : Passage → Option (ℝ × ℕ)
  | .calibrationB => Splice.heldRelease true
  | .calibrationA => Splice.heldRelease false
  | .settlement => Splice.heldRelease laterB

noncomputable def calibratePegs (log : Passage → Option (ℝ × ℕ)) : Option (Cell 7 × Cell 7) := do
  let first ← Splice.calibrate (log .calibrationB)
  let second ← Splice.calibrate (log .calibrationA)
  return (first, second)

theorem earned_pegs (laterB : Bool) : calibratePegs (releases laterB) = some (124, 123) := by
  simp [calibratePegs, releases, (Splice.calibration_voyage true).2.2, (Splice.calibration_voyage false).2.2]

theorem cell_four_pegs : (challenge (4 : Cell 7), challenge ((4 : Cell 7) + 1)) = (124, 123) := by decide

theorem calibrated_cell_four (laterB : Bool) (z : ℝ) :
    (calibratePegs (releases laterB)).map (fun p => atPegs p.1 p.2 z) =
      some (decide (phaseCell 7 z = 4)) := by
  rw [earned_pegs, ← cell_four_pegs]
  exact congrArg some (compound_cell (4 : Cell 7) z)

/-- Keep the two calibrated pegs. On the next receipt, spend eight ordinary pulses once
    and apply both tests to their word. A shorter or missing contract gives no settlement. -/
noncomputable def settleRelease (pegs : Option (Cell 7 × Cell 7)) (receipt : Option (ℝ × ℕ)) :
    Option Bool := do
  let (first, second) ← pegs
  let (z, horizon) ← receipt
  if 8 ≤ horizon then
    let bits := Pulse.receive 8 z
    return wordTicket first second bits
  else none

theorem settlement_from_word (first second : Cell 7) (z : ℝ) (horizon : ℕ) :
    settleRelease (some (first, second)) (some (z, horizon)) =
      if 8 ≤ horizon then some (atPegs first second z) else none := by
  simp [settleRelease, settle_from_word]

private theorem named_answer (fromB laterB : Bool) :
    let peg : Cell 7 := if fromB then 124 else 123
    answer peg (Splice.heldLength laterB) = (fromB || !laterB) ∧
      answer peg (Registered.nativeLength laterB) = (fromB || !laterB) := by
  have h := Splice.calibration_control fromB laterB
  simp only [Splice.registeredPulse, (Splice.calibration_voyage fromB).2.2, Option.map_some,
    Option.some.injEq] at h
  exact ⟨congrArg (fun bits : List Bool => bits.headD false) h.1,
    congrArg (fun bits : List Bool => bits.headD false) h.2⟩

theorem named_readings (laterB : Bool) :
    let readings (z : ℝ) := (calibratePegs (releases laterB)).map (fun p => (answer p.1 z, answer p.2 z))
    readings (Splice.heldLength laterB) = some (true, !laterB) ∧
      readings (Registered.nativeLength laterB) = some (true, !laterB) := by
  have b := named_answer true laterB
  have a := named_answer false laterB
  simp only [if_true, Bool.true_or, Bool.false_eq_true, if_false, Bool.false_or] at b a
  simp [earned_pegs, b, a]

theorem named_settlement (laterB : Bool) :
    let log := releases laterB
    let pegs := calibratePegs log
    settleRelease pegs (log .settlement) = some laterB ∧
      pegs.map (fun p => atPegs p.1 p.2 (Splice.heldLength laterB)) = some laterB ∧
      pegs.map (fun p => atPegs p.1 p.2 (Registered.nativeLength laterB)) = some laterB := by
  have reads := named_readings laterB
  simp only [earned_pegs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at reads
  have enough : 8 ≤ (if laterB then 9 else 10) := by cases laterB <;> decide
  simp [earned_pegs, releases, (Splice.held_release laterB).1, settlement_from_word, enough,
    atPegs, reads]

end Landfall.PegSettlement
