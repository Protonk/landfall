import Arithmetic.MovePassage
import Arithmetic.DenseChecks
import Arithmetic.HalvingVisits

/-! Settled returns on the walk by three halves need not be adjacent. A return
runs from one halving to the next. It is settled when its total is exact and
every peg armed inside it fired. Settled returns that open at positions dense
below the factor force the committed reading. -/
namespace Landfall.DenseReturns

open CarryClock ConsecutiveCopies MovePassage

local notation "m" => (3 / 2 : ℝ)
local notation "X" => orbit m

/-- It is enough that the moves covered by settled returns start at positions
dense in the binade. No two of the returns need be adjacent. -/
theorem settled_returns_force_reading {f : ℝ → ℝ} (rooted : Rooted f)
    (mono : MonotoneOn f (Set.Ico 1 2))
    (dense : DenseChecks.DenselyChecked m
      {i | ∃ n tag, SettledReturn f n tag ∧ n + 1 ≤ i ∧ i < n + 1 + tag.moves}) :
    firstPiece f = Real.logb 2 m ∧ Set.EqOn f (Real.logb 2) (Set.Ico 1 2) := by
  apply DenseChecks.dense_checks_force_reading (by constructor <;> norm_num) rooted mono dense
  rintro i ⟨n, tag, settled, lo, hi⟩
  let k : Fin tag.moves := ⟨i - (n + 1), by omega⟩
  have h := exact_of_settled_return rooted settled k
  have index : n + 1 + (k : ℕ) = i := by dsimp [k]; omega
  rwa [index] at h

/-- It is enough that settled returns open at positions dense in `[1, 3/2)`.
A return that opens below `4/3` is an `H`, and its second move starts at the
silent arrival, which lies at or above `3/2`. -/
theorem settled_openings_force_reading {f : ℝ → ℝ} (rooted : Rooted f)
    (mono : MonotoneOn f (Set.Ico 1 2))
    (openings : ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 3 / 2 →
      ∃ n tag, SettledReturn f n tag ∧ X (n + 1) ∈ Set.Ioo a b) :
    firstPiece f = Real.logb 2 m ∧ Set.EqOn f (Real.logb 2) (Set.Ico 1 2) := by
  apply settled_returns_force_reading rooted mono
  intro a b ha hab hb
  rcases lt_or_ge a (3 / 2) with low | high
  · obtain ⟨n, tag, settled, mem⟩ :=
      openings a (min b (3 / 2)) ha (lt_min hab low) (min_le_right _ _)
    refine ⟨n + 1, ⟨n, tag, settled, le_rfl, ?_⟩, mem.1, mem.2.trans_le (min_le_left _ _)⟩
    cases tag <;> simp [Tag.moves]
  · obtain ⟨n, tag, settled, mem⟩ :=
      openings (2 / 3 * a) (2 / 3 * b) (by linarith) (by linarith) (by linarith)
    have stays : m * X (n + 1) < 2 := by linarith [mem.2]
    cases tag with
    | G =>
      have half : carry m (X (n + 1)) = 1 := settled.1.2
      rw [carry, if_pos stays] at half
      exact absurd half zero_ne_one
    | H =>
      refine ⟨n + 2, ⟨n, .H, settled, by omega, by simp [Tag.moves]⟩, ?_⟩
      have next : X (n + 2) = m * X (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, orbit_succ, step, if_pos stays]
      rw [next]
      constructor <;> linarith [mem.1, mem.2]

/-- Call alternate returns from any first called halving. If every call
settles, the original piece and the whole reading are logarithmic. The report
numbers index the calls for the proof. The caller only toggles one bit. -/
theorem alternate_calls_force_reading {f : ℝ → ℝ} (rooted : Rooted f)
    (mono : MonotoneOn f (Set.Ico 1 2)) {first : ℕ} (start : 0 < first)
    (settles : ∀ n j : ℕ, carry m (X n) = 1 → turns m (n + 1) = first + 2 * j →
      ∃ tag, SettledReturn f n tag) :
    firstPiece f = Real.logb 2 m ∧ Set.EqOn f (Real.logb 2) (Set.Ico 1 2) := by
  apply settled_openings_force_reading rooted mono
  intro a b ha hab hb
  have irr : Irrational (Real.logb 2 m) := by
    simpa using rational_factor (q := 3 / 2) (by norm_num) (by norm_num)
  obtain ⟨n, j, half, count, inside⟩ := HalvingVisits.spaced_openings_dense
    (by constructor <;> norm_num : m ∈ Set.Ioo 1 2) irr start two_ne_zero ha hab hb
  obtain ⟨tag, settled⟩ := settles n j half count
  exact ⟨n, tag, settled, inside⟩

end Landfall.DenseReturns
