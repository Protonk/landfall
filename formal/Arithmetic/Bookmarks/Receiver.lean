import Arithmetic.HalvingTag
import Mathlib.Data.Rat.Cast.Order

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

end Landfall.BookmarkReceiver
