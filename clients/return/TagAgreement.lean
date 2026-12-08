import Arithmetic.BookmarkTrace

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

/-- Select after GHH and listen to GHHH. The twelve-bit receiver still waits,
although every witnessed opening with these seven tags has the first winner. -/
theorem seven_tags_force_first :
    Halves 5 ∧ (List.range 7).map (fun i => report (moveAt 5 i)) =
      [.G, .H, .H, .G, .H, .H, .H] ∧
    (pairAt 5 3 4).verdict = .undecided ∧
    ∀ n, Halves n → SameWord 5 n 7 →
      endpoint n 0 < 262144 / 177147 ∧
      correction (endpoint n 3) < correction (endpoint n 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro n half word
  have three := opening_eq (n := 3) (fun i hi => word i (by omega))
  have seven := opening_eq word
  have frozen : (openingAt n 3).a = 243 / 256 := by rw [← three]; decide +kernel
  have upper := (opening_spec half 7).2.2.2.1
  rw [← seven, show (openingAt 5 7).hi = 262144 / 177147 by decide +kernel] at upper
  refine ⟨upper, ?_⟩
  have coord := (opening_spec half 3).2.1
  rw [frozen] at coord
  have pos : 0 < endpoint n 0 := by
    have lo := (opening_spec half 0).2.2.1
    change 1 ≤ endpoint n 0 at lo
    exact zero_lt_one.trans_le lo
  have diff := signed_difference (b := 243 / 256) pos (by norm_num)
  simp only [coord, if_pos (by norm_num : (243 / 256 : ℚ) < 1),
    show orderedRatio (243 / 256) = 256 / 243 by decide +kernel,
    show |(243 / 256 : ℚ) - 1| = 13 / 256 by decide +kernel] at diff
  have short : (13 / 256 : ℚ) * endpoint n 0 < 23 / 306 := by linarith
  have cut := (above_iff (r := 256 / 243) (t := 23 / 306)
    (by norm_num) (by norm_num)).mp (by decide +kernel)
  have gap := ((Rat.cast_lt (K := ℝ)).mpr short).trans_le cut
  linarith

/-- Give both bookmarks their usual roles: the opening and third closing.
Every verdict sound for all rooted openings of GHH must withhold a name. -/
theorem three_tags_force_wait (out : Verdict)
    (sound : ∀ n, Halves n → BookmarkTrace.publicPrefix n 3 = [.G, .H, .H] →
      match out with
      | .first => correction (endpoint n 3) < correction (endpoint n 0)
      | .second => correction (endpoint n 0) < correction (endpoint n 3)
      | .undecided => True) : out = .undecided := by
  obtain ⟨halvesA, halvesB, _, wordB, _, _, firstWins, secondWins⟩ := BookmarkTrace.opposite_histories
  cases out with
  | first => exact (lt_asymm secondWins (sound 41 halvesB wordB)).elim
  | second => exact (lt_asymm firstWins (sound 10 halvesA (by decide +kernel))).elim
  | undecided => rfl

end TagAgreement
