import Arithmetic.NativeRank

namespace Footprints

open Landfall.NativeCycle Finset

def sortedKeys : List ℕ := [16, 18, 20, 22, 24, 27, 30]
def slips : Finset ℕ := sortedKeys.toFinset

-- A verifier checks the promise about the bag of slips. The equality forgets order.
private theorem grid : ∀ j ∈ slips, 16 ≤ j ∧ j < 2 * 16 := by decide
private theorem complete : slips.image (step 16) = slips := by decide

theorem seven_rank_rotation {k : ℕ} (hk : k ∈ slips) :
    strictRank slips (step 16 k) + 7 * halving 16 k = strictRank slips k + 4 := by
  simpa only [show slips.card = 7 by decide, show wrapCount 16 slips = 4 by decide] using
    rank_rotation grid complete hk

-- The reader indexes the sorted row cyclically. The fourth-place advance is
-- computed by counting the wrapping departures and does not evaluate any successor.
private def atRank (i : Fin 7) : ℕ := sortedKeys[i.val]'i.isLt

def nextSlip (k : ℕ) : ℕ := atRank (Fin.ofNat 7 (strictRank slips k + wrapCount 16 slips))

theorem nextSlip_eq_step {k : ℕ} (hk : k ∈ slips) : nextSlip k = step 16 k := by
  have lands : step 16 k ∈ slips := by
    rw [← complete]
    exact mem_image_of_mem _ hk
  have lifted := seven_rank_rotation hk
  have slot : Fin.ofNat 7 (strictRank slips k + wrapCount 16 slips) =
      Fin.ofNat 7 (strictRank slips (step 16 k)) := by
    apply Fin.ext
    change (strictRank slips k + wrapCount 16 slips) % 7 = strictRank slips (step 16 k) % 7
    rw [show wrapCount 16 slips = 4 by decide]
    omega
  have lookup : ∀ j ∈ slips, atRank (Fin.ofNat 7 (strictRank slips j)) = j := by decide
  rw [nextSlip, slot]
  exact lookup _ lands

/-- Reconstruct the route from the sorted row and the named start. -/
theorem from_sixteen :
    (List.range 8).map (fun i => nextSlip^[i] 16) = [16, 24, 18, 27, 20, 30, 22, 16] := by decide

/-- On the lap the earlier arrivals counter gives the rank of the 5/4 slip. -/
theorem five_fourths : visitsBelow 16 16 7 5 4 = strictRank slips 20 := by
  have distinct : ∀ i ∈ range 7, ∀ j ∈ range 7, orbit 16 16 i = orbit 16 16 j → i = j := by decide
  rw [visitsBelow_eq_lapKeys (by decide : orbit 16 16 7 = 16) (fun _ hi _ hj => distinct _ hi _ hj)]
  decide

-- Stop after the first move and the arrival is 24 while the departure slip is 16.
example : visitsBelow 16 16 1 5 4 = 0 ∧ strictRank (lapKeys 16 16 1) 20 = 1 := by decide

-- Two laps repeat each visit, but sorting the distinct keys still gives seven slips.
example : visitsBelow 16 16 14 5 4 = 4 ∧ strictRank (lapKeys 16 16 14) 20 = 2 := by decide

/-- Alice reads the full grid and Dido reads the complete lap at the same native key. -/
theorem two_readings_at_five_fourths :
    (strictRank ((range 16).image (16 + ·)) 20 : ℚ) / 16 = 1 / 4 ∧
    (strictRank slips 20 : ℚ) / 7 = 2 / 7 := by
  rw [show strictRank ((range 16).image (16 + ·)) 20 = 4 by decide,
    show strictRank slips 20 = 2 by decide]
  norm_num

end Footprints
