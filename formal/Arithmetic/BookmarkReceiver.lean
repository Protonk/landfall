import Arithmetic.DayComparison

/-! Dido's executable record for a pair of witnessed halvings. The two slots
name the first and second bookmarked occurrences in order of selection. -/
namespace Landfall.BookmarkReceiver

open MovePassage

def factor : Tag → ℚ | .G => 3 / 4 | .H => 9 / 8

structure Opening where
  a : ℚ
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def start : Opening := ⟨1, 1, 3 / 2⟩

def Opening.hear (s : Opening) (tag : Tag) : Opening :=
  let a := s.a * factor tag
  ⟨a, max s.lo (1 / a), min s.hi ((3 / 2) / a)⟩

def orderedRatio (b : ℚ) : ℚ := max b b⁻¹

structure Cell where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

/-- For a nonnegative threshold in lowest terms, compare two rational powers. -/
def above (r t : ℚ) : Bool := decide ((2 : ℚ) ^ t.num.toNat ≤ r ^ t.den)

def Cell.bisect (c : Cell) (r : ℚ) : Cell :=
  let mid := (c.lo + c.hi) / 2
  if above r mid then ⟨mid, c.hi⟩ else ⟨c.lo, mid⟩

def logCell (r : ℚ) : ℕ → Cell
  | 0 => ⟨0, 1⟩
  | n + 1 => (logCell r n).bisect r

structure Pair where
  opening : Opening
  b : ℚ
  logSpan : Cell
  deriving Repr, DecidableEq

/-- At selection, compute one byte of log precision. Each further report
bisects once more and tightens the bounds on the original opening. -/
def bookmark (s : Opening) : Pair := ⟨s, s.a, logCell (orderedRatio s.a) 8⟩

def Pair.hear (s : Pair) (tag : Tag) : Pair :=
  ⟨s.opening.hear tag, s.b, s.logSpan.bisect (orderedRatio s.b)⟩

inductive Verdict | undecided | first | second deriving Repr, DecidableEq

def Pair.verdict (s : Pair) : Verdict :=
  let scale := |s.b - 1|
  if scale * s.opening.hi ≤ s.logSpan.lo then
    if s.b < 1 then .first else .second
  else if s.logSpan.hi ≤ scale * s.opening.lo then
    if s.b < 1 then .second else .first
  else .undecided

/-- Carry the two occurrence handles across a change of receiver. Arithmetic
never inspects a handle. A definite verdict returns the selected handle. -/
structure Handoff (ι : Type*) where
  first : ι
  second : ι
  calculation : Pair
  deriving Repr, DecidableEq

def Handoff.hear {ι} (s : Handoff ι) (tag : Tag) : Handoff ι :=
  { s with calculation := s.calculation.hear tag }

def Handoff.winner {ι} (s : Handoff ι) : Option ι :=
  match s.calculation.verdict with
  | .undecided => none
  | .first => some s.first
  | .second => some s.second

theorem Pair.undecided_iff (s : Pair) : s.verdict = .undecided ↔
    s.logSpan.lo < |s.b - 1| * s.opening.hi ∧ |s.b - 1| * s.opening.lo < s.logSpan.hi := by
  by_cases low : |s.b - 1| * s.opening.hi ≤ s.logSpan.lo <;>
    by_cases high : s.logSpan.hi ≤ |s.b - 1| * s.opening.lo <;>
    by_cases side : s.b < 1 <;> simp [Pair.verdict, low, high, side, ← not_le]

theorem above_iff {r t : ℚ} (hr : 0 < r) (ht : 0 ≤ t) :
    above r t = true ↔ (t : ℝ) ≤ Real.logb 2 r := by
  have rpos : (0 : ℝ) < r := by exact_mod_cast hr
  have logs := Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (pow_pos (by norm_num : (0 : ℝ) < 2) t.num.toNat) (pow_pos rpos t.den)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at logs
  have num : (t.num.toNat : ℝ) = t.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ht)
  have den : (0 : ℝ) < t.den := by exact_mod_cast t.den_pos
  simp only [above, decide_eq_true_eq]
  rw [Rat.cast_def t, div_le_iff₀ den, mul_comm (Real.logb 2 _), ← num]
  exact_mod_cast logs.symm

/-- Half-open log enclosure and its exact width after a given number of splits. -/
theorem logCell_spec {r : ℚ} (hr : r ∈ Set.Ico 1 2) (n : ℕ) :
    let c := logCell r n
    0 ≤ c.lo ∧ (c.lo : ℝ) ≤ Real.logb 2 r ∧ Real.logb 2 r < (c.hi : ℝ) ∧
      c.hi - c.lo = (1 / 2 : ℚ) ^ n := by
  have pos := zero_lt_one.trans_le hr.1
  have mem := Pulse.log_normalized (x := (r : ℝ)) ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  induction n with
  | zero =>
    simpa [logCell] using And.intro (by decide : (0 : ℚ) ≤ 0)
      (And.intro mem.1 (And.intro mem.2 (by norm_num : (1 : ℚ) - 0 = 1)))
  | succ n ih =>
    obtain ⟨lo, low, high, width⟩ := ih
    let c := logCell r n
    let mid := (c.lo + c.hi) / 2
    have inc : c.lo < c.hi := by
      have h : 0 < c.hi - c.lo := width.symm ▸ (by positivity : 0 < (1 / 2 : ℚ) ^ n)
      linarith
    have midpos : 0 ≤ mid := by dsimp [mid]; linarith [show 0 ≤ c.lo from lo]
    change 0 ≤ (c.bisect r).lo ∧ ((c.bisect r).lo : ℝ) ≤ _ ∧ _ < ((c.bisect r).hi : ℝ) ∧
      (c.bisect r).hi - (c.bisect r).lo = _
    by_cases h : above r mid = true
    · simp only [Cell.bisect, show (c.lo + c.hi) / 2 = mid from rfl, h, if_true]
      refine ⟨midpos, (above_iff pos midpos).mp h, high, ?_⟩
      rw [pow_succ, ← width]
      dsimp [mid, c]
      ring
    · have upper := lt_of_not_ge (mt (above_iff pos midpos).mpr h)
      simp only [Cell.bisect, show (c.lo + c.hi) / 2 = mid from rfl, if_neg h]
      refine ⟨lo, low, upper, ?_⟩
      rw [pow_succ, ← width]
      dsimp [mid, c]
      ring

/-- Orient the difference from first to second, retaining their names when b < 1. -/
theorem signed_difference {x b : ℚ} (hx : 0 < x) (hb : 0 < b) :
    let gap := Real.logb 2 (orderedRatio b : ℝ) - ((|b - 1| * x : ℚ) : ℝ)
    correction ((b * x : ℚ) : ℝ) - correction (x : ℝ) = if b < 1 then - gap else gap := by
  have xpos : (0 : ℝ) < x := by exact_mod_cast hx
  have bpos : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [DayComparison.advance_difference, Rat.cast_mul, Real.logb_mul bpos.ne' xpos.ne']
  by_cases lt : b < 1
  · have le : b ≤ b⁻¹ := lt.le.trans ((one_le_inv₀ hb).mpr lt.le)
    simp only [if_pos lt, orderedRatio, max_eq_right le, Rat.cast_inv, Real.logb_inv,
      abs_of_neg (sub_neg.mpr lt), Rat.cast_neg, Rat.cast_sub, Rat.cast_one]
    ring
  · have ge := le_of_not_gt lt
    have le : b⁻¹ ≤ b := ((inv_le_one₀ hb).mpr ge).trans ge
    simp only [if_neg lt, orderedRatio, max_eq_left le, abs_of_nonneg (sub_nonneg.mpr ge),
      Rat.cast_sub, Rat.cast_one]
    ring

end Landfall.BookmarkReceiver
