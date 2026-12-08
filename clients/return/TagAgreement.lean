import Arithmetic.HalvingBookmarks

namespace TagAgreement
open Landfall Landfall.HalvingBookmarks Landfall.BookmarkReceiver Landfall.MovePassage Landfall.CarryClock

/-- The same report at each public index before the cutoff. -/
def SameWord (a b length : ℕ) : Prop :=
  ∀ i < length, report (moveAt a i) = report (moveAt b i)

private theorem opening_eq {a b n : ℕ} (w : SameWord a b n) :
    openingAt a n = openingAt b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [openingAt, openingAt, ih (fun i hi => w i (by omega)), w n (by omega)]

theorem same_record {a b j k : ℕ} (w : SameWord a b (j + k)) :
    pairAt a j k = pairAt b j k := by
  have selected : openingAt a j = openingAt b j :=
    opening_eq (fun i hi => w i (by omega))
  rw [pair_record, pair_record, selected, opening_eq w]

/-- Every witnessed pair has a finite public word that forces the same strict
comparison for every witnessed opening reading that word, with selection at j. -/
theorem word_forces_order {a j : ℕ} (ha : Halves a) (hj : 0 < j) :
    ∃ k, (∀ b, Halves b → SameWord a b (j + k) →
      correction (endpoint b j) < correction (endpoint b 0)) ∨
      (∀ b, Halves b → SameWord a b (j + k) →
      correction (endpoint b 0) < correction (endpoint b j)) := by
  obtain ⟨k, decides⟩ := verdict_eventually ha hj
  refine ⟨k, ?_⟩
  cases v : (pairAt a j k).verdict with
  | undecided => exact (decides k (le_refl k) v).elim
  | first =>
    left
    intro b hb w
    simpa only [← same_record w, v] using verdict_sound hb hj k
  | second =>
    right
    intro b hb w
    simpa only [← same_record w, v] using verdict_sound hb hj k

end TagAgreement
