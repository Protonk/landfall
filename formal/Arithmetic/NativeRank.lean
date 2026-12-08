import Arithmetic.NativeCycle

/-! Reconstruct a rounded successor from an unordered set of native keys. -/
namespace Landfall.NativeCycle

open Finset

/-- Zero-based rank, counting keys strictly below the cut. -/
def strictRank (S : Finset ℕ) (t : ℕ) : ℕ := (S.filter (· < t)).card

/-- Number of departures that cross the seam, counted once per key. -/
def wrapCount (N : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, halving N j

/-- A pair of keys keeps its order on either branch. Across branches the wrap credit
accounts for the reversal. Injectivity on the supplied keys excludes a rounding tie. -/
private theorem compare_successors {N j k : ℕ} (hj : N ≤ j ∧ j < 2 * N)
    (hk : N ≤ k ∧ k < 2 * N) (untied : step N j = step N k → j = k) :
    (if step N j < step N k then 1 else 0) + halving N k =
      (if j < k then 1 else 0) + halving N j := by
  by_cases wj : 3 * j < 4 * N <;> by_cases wk : 3 * k < 4 * N <;>
    simp only [step, halving, wj, wk, if_true, if_false] at untied ⊢ <;>
    split_ifs <;> omega

/-- On a complete lap the sorted successor advances by the number of wraps. The
finite image equality certifies that every slip occurs as a landing. It also works
for a union of cycles and takes no traversal order as input. -/
theorem rank_rotation {N : ℕ} {S : Finset ℕ}
    (grid : ∀ j ∈ S, N ≤ j ∧ j < 2 * N) (complete : S.image (step N) = S)
    {k : ℕ} (hk : k ∈ S) :
    strictRank S (step N k) + S.card * halving N k = strictRank S k + wrapCount N S := by
  have inj : Set.InjOn (step N) S := card_image_iff.mp (congrArg card complete)
  have arrival : strictRank S (step N k) =
      ∑ j ∈ S, if step N j < step N k then 1 else 0 := by
    conv_lhs => rw [← complete, strictRank, card_filter, sum_image inj]
  have pairs := sum_congr (s₁ := S) (s₂ := S) rfl fun j hj =>
    compare_successors (grid j hj) (grid k hk) (fun eq => inj hj hk eq)
  rw [arrival]
  simpa only [strictRank, wrapCount, card_filter, sum_add_distrib,
    sum_const, smul_eq_mul] using pairs

/-- Unordered departures at times 0 through p-1. A repeated key gets one slip. -/
def lapKeys (N start p : ℕ) : Finset ℕ := (range p).image (orbit N start)

/-- Closing the walk makes its set of departures exactly its set of landings. -/
theorem image_lapKeys {N start p : ℕ} (closed : orbit N start p = start) :
    (lapKeys N start p).image (step N) = lapKeys N start p := by
  rw [lapKeys, image_image]
  ext j
  simp only [mem_image, mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases next : i + 1 < p
    · exact ⟨i + 1, next, rfl⟩
    · have last : i + 1 = p := by omega
      exact ⟨0, by omega, (last ▸ closed : orbit N start (i + 1) = start).symm⟩
  · rintro ⟨i, hi, rfl⟩
    cases i with
    | zero =>
      refine ⟨p - 1, by omega, ?_⟩
      change orbit N start (p - 1 + 1) = start
      rwa [show p - 1 + 1 = p by omega]
    | succ i => exact ⟨i, by omega, rfl⟩

private theorem closed_sum {N start p : ℕ} (closed : orbit N start p = start)
    (f : ℕ → ℕ) :
    ∑ i ∈ range p, f (orbit N start (i + 1)) = ∑ i ∈ range p, f (orbit N start i) := by
  have shift := (sum_range_succ' (fun i => f (orbit N start i)) p).symm.trans
    (sum_range_succ (fun i => f (orbit N start i)) p)
  simpa only [closed, orbit, Nat.add_right_cancel_iff] using shift

/-- The library counts arrivals 1 through p, whereas the slips are the distinct
departures 0 through p-1. Closure shifts the endpoints and injectivity allows
the times to be replaced by the set of slips. -/
theorem visitsBelow_eq_lapKeys {N start p : ℕ} (closed : orbit N start p = start)
    (distinct : Set.InjOn (orbit N start) (range p)) (a b : ℕ) :
    visitsBelow N start p a b = ((lapKeys N start p).filter (fun j => b * j < a * N)).card := by
  unfold visitsBelow lapKeys
  rw [card_filter, card_filter, sum_image distinct]
  exact closed_sum closed (fun j => if b * j < a * N then 1 else 0)

end Landfall.NativeCycle
