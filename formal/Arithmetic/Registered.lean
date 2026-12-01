import Arithmetic.Rising
import Arithmetic.NamedRuns

/-! A dyadic shift is chosen after the segment is released. -/
namespace Landfall.Registered

open Pulse

/-- The phase of the j-th point of the depth-d dyadic grid. Adding it shifts a phase by j cells. -/
noncomputable def gridPhase (d : ℕ) (j : Fin (2^d)) : ℝ := j.val / (2:ℝ)^d
/-- The k-pulse word of a phase after a shift by j cells of the depth-d grid. -/
noncomputable def read (k d : ℕ) (j : Fin (2^d)) (z : ℝ) := phaseWord k (z + gridPhase d j)

private noncomputable def cell (d : ℕ) (z : ℝ) := ⌊(2:ℝ)^d * Int.fract z⌋₊

private theorem cell_bound (d : ℕ) (z : ℝ) : cell d z < 2^d := by
  apply (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg z))).mpr
  push_cast
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one z) (show (0:ℝ)<2^d by positivity)

private theorem address_phaseWord (d : ℕ) (z : ℝ) : Reader.address (phaseWord d z) = cell d z :=
  (word_floor ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ d).2

private theorem phaseWord_eq {d : ℕ} {x y : ℝ} : phaseWord d x = phaseWord d y ↔ cell d x = cell d y := by
  rw [← address_phaseWord, ← address_phaseWord]
  exact ⟨congrArg _, Reader.address_injective_at_length (by simp [phaseWord, word_length])⟩

/-- Removing whole turns commutes with taking the integer cell modulo its grid size. -/
private theorem cell_mod (d : ℕ) (z : ℝ) : (cell d z : ℤ) = ⌊(2:ℝ)^d * z⌋ % (2:ℤ)^d := by
  have bound : (cell d z : ℤ) < (2:ℤ)^d := by exact_mod_cast cell_bound d z
  have split : (2:ℝ)^d*z = (2:ℝ)^d*Int.fract z + ((2^d * ⌊z⌋ : ℤ) : ℝ) := by
    push_cast
    rw [← mul_add, Int.fract_add_floor]
  rw [split, Int.floor_add_intCast, Int.add_mul_emod_self_left,
    ← Int.natCast_floor_eq_floor (mul_nonneg (by positivity) (Int.fract_nonneg z))]
  exact (Int.emod_eq_of_lt (by positivity) bound).symm

/-- The pulse address of any real phase, including negative phases and whole turns. -/
theorem address_mod (d : ℕ) (z : ℝ) :
    (Reader.address (phaseWord d z) : ℤ) = ⌊(2:ℝ)^d * z⌋ % (2:ℤ)^d := by
  rw [address_phaseWord, cell_mod]

private theorem shifted_cell (d : ℕ) (j : Fin (2^d)) (z : ℝ) :
    cell d (z + gridPhase d j) = (cell d z + j.val) % 2^d := by
  have scaled : (2:ℝ)^d * (z + gridPhase d j) = (2:ℝ)^d*z + j.val := by
    rw [gridPhase, mul_add]; field_simp
  have eq : (cell d (z + gridPhase d j) : ℤ) = ((cell d z : ℤ) + j.val) % (2:ℤ)^d := by
    rw [cell_mod, cell_mod, scaled, Int.floor_add_natCast, Int.emod_add_emod]
  exact_mod_cast eq

private theorem first_bit (e : ℕ) (z : ℝ) :
    phaseWord 1 z = [decide (2^e ≤ cell (e+1) z)] := by
  have test : 2^e ≤ cell (e+1) z ↔ 1 ≤ 2 * Int.fract z := by
    rw [cell, Nat.le_floor_iff (mul_nonneg (by positivity) (Int.fract_nonneg z))]
    push_cast
    rw [pow_succ, mul_assoc]
    exact (le_mul_iff_one_le_right (by positivity : (0:ℝ)<2^e))
  change (doubleStep (Int.fract z)).1 :: [] = _
  by_cases half : 1 ≤ 2*Int.fract z <;> simp [doubleStep, half, test]

private theorem shorter {a b : ℝ} {k n : ℕ} (le : k ≤ n) (eq : phaseWord n a = phaseWord n b) :
    phaseWord k a = phaseWord k b := by
  simpa only [phaseWord, take_word _ le] using congrArg (List.take k) eq

private theorem lift_gridPhase {d n : ℕ} (le : d ≤ n) (j : Fin (2^d)) : ∃ t : Fin (2^n), gridPhase d j = gridPhase n t := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le le
  let t : Fin (2^(d+e)) := ⟨j.val*2^e, by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right j.isLt (by positivity)⟩
  exact ⟨t, by simp [t, gridPhase, pow_add]; field_simp⟩

/-- Rotations of the upper half of a finite circle separate all of its cells. -/
private theorem halves_separate {H a b : ℕ} (hH : 0 < H) (ha : a < H*2) (hb : b < H*2)
    (all : ∀ j : Fin (H*2), H ≤ (a+j.val) % (H*2) ↔ H ≤ (b+j.val) % (H*2)) : a = b := by
  have exclude {a b : ℕ} (ha : a < H*2) (hb : b < H*2) (lt : a < b)
      (test : ∀ j : Fin (H*2), H ≤ (a+j.val) % (H*2) ↔ H ≤ (b+j.val) % (H*2)) : False := by
    have same := test ⟨0, by omega⟩
    simp only [Nat.add_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at same
    let j := H*2-b
    have wraps := test ⟨j, by dsimp [j]; omega⟩
    have right : b+j = H*2 := by dsimp [j]; omega
    have left : a+j < H*2 := by dsimp [j]; omega
    have upper : H ≤ a+j := by dsimp [j]; omega
    simp [right, Nat.mod_eq_of_lt left, upper, hH.ne'] at wraps
  rcases lt_trichotomy a b with lt | eq | gt
  · exact (exclude ha hb lt all).elim
  · exact eq
  · exact (exclude hb ha gt (fun j => (all j).symm)).elim

/-- For at least one pulse, all depth-d shifts resolve exactly the cells at max(k,d).
The shift is selectable after release, for arbitrary real phases including wraparound. -/
theorem registered_iff (x y : ℝ) (k d : ℕ) (hk : 1 ≤ k) :
    (∀ j : Fin (2^d), read k d j x = read k d j y) ↔ phaseWord (max k d) x = phaseWord (max k d) y := by
  constructor
  · intro all
    by_cases le : d ≤ k
    · rw [max_eq_left le]
      simpa [read, gridPhase] using all ⟨0, by positivity⟩
    · rw [max_eq_right (by omega : k ≤ d), phaseWord_eq]
      obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
      apply halves_separate (H := 2^e) (by positivity) (by simpa [pow_succ] using cell_bound (e+1) x)
        (by simpa [pow_succ] using cell_bound (e+1) y)
      intro j
      let t : Fin (2^(e+1)) := ⟨j.val, by simp [pow_succ, j.isLt]⟩
      have obs := shorter hk (all t)
      rw [first_bit e, first_bit e] at obs
      simpa [shifted_cell, pow_succ, t] using obs
  · intro ordinary j
    obtain ⟨t, same⟩ := lift_gridPhase (le_max_right k d) j
    apply shorter (le_max_left k d)
    rw [same, phaseWord_eq, shifted_cell, shifted_cell, phaseWord_eq.mp ordinary]

open LastBit (cutPrefix)

noncomputable def nativeLength (u : Bool) := Rising.phase 5 (Reader.address (cutPrefix u))

private theorem native_word (u : Bool) (k : ℕ) : phaseWord k (nativeLength u) = reference k (cutPrefix u) := by
  rw [Rising.reference_phase, nativeLength, show (cutPrefix u).length = 5 from rfl]

private theorem named_cells (u : Bool) : cell 8 (nativeLength u) = if u then 4 else 5 := by
  rw [← address_phaseWord, native_word, NamedRuns.native_eight]
  cases u <;> rfl

def shift123 : Fin (2^8) := ⟨123, by decide⟩

theorem named_shift_one (u : Bool) : read 1 8 shift123 (nativeLength u) = [!u] := by
  rw [read, first_bit 7, shifted_cell, named_cells]
  cases u <;> decide

theorem overwrite_shift_failure (w : Reader.Charge Division.DigitState) :
    ∃ u, read 1 8 shift123 (segment (SixBit.register false false) w (cutPrefix u)) ≠
      read 1 8 shift123 (nativeLength u) := by
  by_contra! both
  have merge := merged_segment (M := SixBit.register false false) w (p := cutPrefix false)
    (q := cutPrefix true) rfl (by decide)
  have clash := (both false).symm.trans ((congrArg (read 1 8 shift123) merge).trans (both true))
  simp [named_shift_one] at clash

theorem seven_shifts_agree (j : Fin (2^7)) : read 1 7 j (nativeLength false) = read 1 7 j (nativeLength true) := by
  apply (registered_iff _ _ 1 7 (by decide)).mpr _ j
  change phaseWord 7 _ = phaseWord 7 _
  have h (u : Bool) := NamedRuns.overwrite_seven u
  rw [native_word, native_word, ← h false, ← h true, segment_charge, segment_charge]
  rfl

theorem held_all_eight_shifts (u : Bool) (j : Fin (2^8)) :
    read 1 8 j (segment (SixBit.register false true) NamedRuns.heldWeights (cutPrefix u)) =
      read 1 8 j (nativeLength u) := by
  exact (registered_iff _ _ 1 8 (by decide)).mpr ((NamedRuns.held_eight u).trans (native_word u 8).symm) j

/-- One registered answer computed from a stored ordinary word on the same grid. -/
def wordAnswer (e : ℕ) (j : Fin (2^(e+1))) (bits : List Bool) : Bool :=
  decide (2^e ≤ (Reader.address bits + j.val) % 2^(e+1))

theorem read_from_word (e : ℕ) (j : Fin (2^(e+1))) (z : ℝ) :
    read 1 (e+1) j z = [wordAnswer e j (phaseWord (e+1) z)] := by
  rw [read, first_bit, shifted_cell, wordAnswer, address_phaseWord]

theorem read_address (d : ℕ) (j : Fin (2^d)) (z : ℝ) :
    Reader.address (read d d j z) = (Reader.address (phaseWord d z) + j.val) % 2^d := by
  rw [read, address_phaseWord, shifted_cell, address_phaseWord]

end Landfall.Registered
