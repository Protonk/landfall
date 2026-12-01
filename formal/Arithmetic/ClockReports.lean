import Arithmetic.PegSettlement

namespace Landfall.ClockReports

open PegLaw

def bit (k : Cell 7) (i : Fin 8) := k.val.testBit (7-i.val)

private theorem bits_address : ∀ k : Cell 7, Reader.address (List.ofFn (bit k)) = k.val := by decide +kernel

theorem ordinary_word (z : ℝ) : Pulse.receive 8 z = List.ofFn (bit (phaseCell 7 z)) := by
  apply Reader.address_injective_at_length
  · simp [Pulse.receive, Pulse.word_length]
  · rw [bits_address]; rfl

theorem registered_word (p : Cell 7) (z : ℝ) :
    Registered.read 8 8 p z = List.ofFn (bit (phaseCell 7 z + p)) := by
  apply Reader.address_injective_at_length
  · simp [Registered.read, Pulse.receive, Pulse.word_length]
  · rw [bits_address, Registered.read_address]; rfl

/-- Register once, run eight pulses, publish only the selected pulse (index zero is the first). -/
noncomputable def pulse (p : Cell 7) (i : Fin 8) (z : ℝ) : Bool :=
  (Registered.read 8 8 p z)[i.val]?.getD false

theorem pulse_at (p : Cell 7) (i : Fin 8) (z : ℝ) :
    pulse p i z = bit (phaseCell 7 z + p) i := by
  rw [pulse, registered_word]
  fin_cases i <;> rfl

noncomputable def lastTwo (z : ℝ) := (bit (phaseCell 7 z) 6, bit (phaseCell 7 z) 7)

theorem three_reports (z : ℝ) :
    pulse 123 6 z = ((lastTwo z).1 == (lastTwo z).2) ∧
    pulse 124 6 z = (lastTwo z).1 ∧ pulse 124 7 z = (lastTwo z).2 := by
  have table : ∀ k : Cell 7, bit (k+123) 6 = (bit k 6 == bit k 7) ∧
    bit (k+124) 6 = bit k 6 ∧ bit (k+124) 7 = bit k 7 := by decide +kernel
  simpa only [pulse_at, lastTwo] using table (phaseCell 7 z)

noncomputable def publish (receipt : Option (ℝ × ℕ)) (p : Cell 7) (i : Fin 8) : Option Bool := do
  let (z, h) ← receipt
  if 8 ≤ h then return pulse p i z else none

theorem named_publication (u : Bool) (p : Cell 7) (i : Fin 8) :
    publish (Splice.heldRelease u) p i = some (pulse p i (Registered.nativeLength u)) := by
  have word : Pulse.receive 8 (Splice.heldLength u) = Pulse.receive 8 (Registered.nativeLength u) :=
    (PulseVoyages.held_eight u).trans (Rising.reference_phase 8 (LastBit.cutPrefix u))
  have same := (Registered.registered_iff _ _ 8 8 (by decide)).mpr word p
  simp [publish, (Splice.held_release u).1, show 8 ≤ (if u then 9 else 10) by cases u <;> decide, pulse, same]

noncomputable def reportPrice {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℝ) (p : Cell 7) (i : Fin 8) :=
  price w (fun t => pulse p i (z t))

noncomputable def pairMass {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℝ) (a b : Bool) :=
  Suffix.finiteLaw w (fun t => lastTwo (z t)) {(a,b)}

/-- Three separately sampled prices under the same normalized starting law give the four atoms. -/
theorem pair_reconstruction {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℝ) (norm : ∑ i, w i = 1) :
    let x := reportPrice w z 124 6
    let y := reportPrice w z 124 7
    let c := reportPrice w z 123 6
    let m := pairMass w z
    m false false = (1-x-y+c)/2 ∧ m false true = (1-x+y-c)/2 ∧
    m true false = (1+x-y-c)/2 ∧ m true true = (x+y+c-1)/2 := by
  let m := pairMass w z
  have group (f : Bool × Bool → Bool) :
      price w (fun t => f (lastTwo (z t))) =
        (if f (true,true) then m true true else 0) + (if f (true,false) then m true false else 0) +
        ((if f (false,true) then m false true else 0) + (if f (false,false) then m false false else 0)) := by
    rw [group_price w (fun t => lastTwo (z t)) f]
    simp [price, Fintype.sum_prod_type, m, pairMass]
  have hx : reportPrice w z 124 6 = m true true + m true false := by
    simpa only [reportPrice, (three_reports _).2.1, if_true, Bool.false_eq_true, if_false, add_zero] using group Prod.fst
  have hy : reportPrice w z 124 7 = m true true + m false true := by
    simpa only [reportPrice, (three_reports _).2.2, if_true, Bool.false_eq_true, if_false, add_zero] using group Prod.snd
  have hc : reportPrice w z 123 6 = m true true + m false false := by
    simpa [reportPrice, (three_reports _).1] using group (fun p => p.1 == p.2)
  have total : m true true + m true false + (m false true + m false false) = 1 := by
    simpa [price, norm] using (group (fun _ => true)).symm
  change m false false = _ ∧ m false true = _ ∧ m true false = _ ∧ m true true = _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hx, hy, hc, total]

def controlCell (second coin : Bool) : Cell 7 :=
  if second then (if coin then 5 else 2) else (if coin then 6 else 1)

noncomputable def controlPhase (second coin : Bool) := Registered.peg 8 (controlCell second coin)

theorem control_prices (second choose124 : Bool) (i : Fin 8) :
    let p : Cell 7 := if choose124 then 124 else 123
    reportPrice (fun _ : Bool => 1/2) (controlPhase second) p i =
      if !choose124 && i == 6 then 0 else 1/2 := by
  simp only [reportPrice, price, Fintype.sum_bool, pulse_at, controlPhase, cell_at_peg]
  cases second <;> cases choose124 <;> fin_cases i <;> norm_num +decide [bit, controlCell]

theorem control_reports (choose124 : Bool) (i : Fin 8) :
    let p : Cell 7 := if choose124 then 124 else 123
    reportPrice (fun _ : Bool => 1/2) (controlPhase false) p i =
      reportPrice (fun _ : Bool => 1/2) (controlPhase true) p i :=
  (control_prices false choose124 i).trans (control_prices true choose124 i).symm

theorem control_last_three :
    let hit (z : ℝ) := decide ((phaseCell 7 z).val % 8 = 1)
    price (fun _ : Bool => 1/2) (fun t => hit (controlPhase false t)) = 1/2 ∧
    price (fun _ : Bool => 1/2) (fun t => hit (controlPhase true t)) = 0 := by
  simp only [price, Fintype.sum_bool, controlPhase, cell_at_peg]
  norm_num +decide [controlCell]

end Landfall.ClockReports
