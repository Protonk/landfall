import Arithmetic.WindowLaw
import Arithmetic.Splice

namespace Landfall.CellTests

open WindowLaw

/-- Each fair draw selects one of two antipodal cells. -/
def fourCell (odd coin : Bool) : Cell 1 :=
  if odd then (if coin then 3 else 1) else (if coin then 2 else 0)

noncomputable def fourPhase (odd coin : Bool) := Registered.gridPhase 2 (fourCell odd coin)

theorem four_cell_masses (odd : Bool) (k : Cell 1) :
    cellMass 1 (fun _ : Bool => 1/2) (fourPhase odd) k =
      if k.val % 2 = odd.toNat then 1/2 else 0 := by
  simp only [cellMass, Suffix.finiteLaw, Fintype.sum_bool, fourPhase, cell_at_gridPhase, Set.mem_singleton_iff]
  cases odd <;> fin_cases k <;> norm_num [fourCell, Fin.ext_iff]

theorem four_single_masses (odd : Bool) (shift : Cell 1) :
    eventMass (fun _ : Bool => 1/2) (fun i => answer shift (fourPhase odd i)) = 1/2 := by
  obtain ⟨j, rfl⟩ := (windowShift_involutive 1).surjective shift
  simp only [eventMass, Fintype.sum_bool, answer_window, fourPhase, cell_at_gridPhase]
  cases odd <;> fin_cases j <;> norm_num +decide [window, fourCell]

/-- The two coins are independent. Each ordered pair of draws has weight one quarter. -/
theorem four_independent (odd : Bool) (j : Cell 1) :
    eventMass (fun _ : Bool × Bool => 1/4) (fun pair =>
      answer (windowShift j) (fourPhase odd pair.1) && !answer (windowShift (j+1)) (fourPhase odd pair.2)) = 1/4 := by
  simp only [eventMass, Fintype.sum_prod_type, Fintype.sum_bool, answer_window, fourPhase, cell_at_gridPhase]
  cases odd <;> fin_cases j <;> norm_num +decide [window, fourCell]

theorem four_same_draw_masses :
    eventMass (fun _ : Bool => 1/2) (fun i => cellTest (0 : Cell 1) (fourPhase false i)) = 1/2 ∧
    eventMass (fun _ : Bool => 1/2) (fun i => cellTest (0 : Cell 1) (fourPhase true i)) = 0 := by
  simp only [cellTest_mass, four_cell_masses]
  norm_num

/-- Three separate runs. The test run may repeat a named input and release the same
    length and horizon as a calibration. It remains a later run. -/
inductive Slot where
  | calibrationB | calibrationA | test

noncomputable def releases (laterB : Bool) : Slot → Option (ℝ × ℕ)
  | .calibrationB => Splice.heldRelease true
  | .calibrationA => Splice.heldRelease false
  | .test => Splice.heldRelease laterB

noncomputable def calibrateShifts (release : Slot → Option (ℝ × ℕ)) : Option (Cell 7 × Cell 7) := do
  let first ← Splice.calibrate (release .calibrationB)
  let second ← Splice.calibrate (release .calibrationA)
  return (first, second)

theorem calibrated_shifts (laterB : Bool) : calibrateShifts (releases laterB) = some (124, 123) := by
  simp [calibrateShifts, releases, (Splice.calibration_run true).2.2, (Splice.calibration_run false).2.2]

theorem cell_four_shifts : (windowShift (4 : Cell 7), windowShift ((4 : Cell 7) + 1)) = (124, 123) := by decide

theorem calibrated_cell_four (laterB : Bool) (z : ℝ) :
    (calibrateShifts (releases laterB)).map (fun p => yesThenNo p.1 p.2 z) =
      some (decide (phaseCell 7 z = 4)) := by
  rw [calibrated_shifts, ← cell_four_shifts]
  exact congrArg some (cellTest_eq (4 : Cell 7) z)

/-- Keep the two calibrated shifts. On the next release, read eight ordinary pulses once and
    apply both tests to their word. A shorter horizon or a missing release gives no answer. -/
noncomputable def testRelease (shifts : Option (Cell 7 × Cell 7)) (release : Option (ℝ × ℕ)) :
    Option Bool := do
  let (first, second) ← shifts
  let (z, horizon) ← release
  if 8 ≤ horizon then
    let bits := Pulse.phaseWord 8 z
    return wordYesThenNo first second bits
  else none

theorem testRelease_from_word (first second : Cell 7) (z : ℝ) (horizon : ℕ) :
    testRelease (some (first, second)) (some (z, horizon)) =
      if 8 ≤ horizon then some (yesThenNo first second z) else none := by
  simp [testRelease, yesThenNo_from_word]

private theorem named_answer (fromB laterB : Bool) :
    let shift : Cell 7 := if fromB then 124 else 123
    answer shift (Splice.heldLength laterB) = (fromB || !laterB) ∧
      answer shift (Registered.nativeLength laterB) = (fromB || !laterB) := by
  have h := Splice.calibration_control fromB laterB
  simp only [Splice.registeredPulse, (Splice.calibration_run fromB).2.2, Option.map_some,
    Option.some.injEq] at h
  exact ⟨congrArg (fun bits : List Bool => bits.headD false) h.1,
    congrArg (fun bits : List Bool => bits.headD false) h.2⟩

theorem named_readings (laterB : Bool) :
    let readings (z : ℝ) := (calibrateShifts (releases laterB)).map (fun p => (answer p.1 z, answer p.2 z))
    readings (Splice.heldLength laterB) = some (true, !laterB) ∧
      readings (Registered.nativeLength laterB) = some (true, !laterB) := by
  have b := named_answer true laterB
  have a := named_answer false laterB
  simp only [if_true, Bool.true_or, Bool.false_eq_true, if_false, Bool.false_or] at b a
  simp [calibrated_shifts, b, a]

theorem named_test (laterB : Bool) :
    let release := releases laterB
    let shifts := calibrateShifts release
    testRelease shifts (release .test) = some laterB ∧
      shifts.map (fun p => yesThenNo p.1 p.2 (Splice.heldLength laterB)) = some laterB ∧
      shifts.map (fun p => yesThenNo p.1 p.2 (Registered.nativeLength laterB)) = some laterB := by
  have reads := named_readings laterB
  simp only [calibrated_shifts, Option.map_some, Option.some.injEq, Prod.mk.injEq] at reads
  have enough : 8 ≤ (if laterB then 9 else 10) := by cases laterB <;> decide
  simp [calibrated_shifts, releases, (Splice.held_release laterB).1, testRelease_from_word, enough,
    yesThenNo, reads]

end Landfall.CellTests
