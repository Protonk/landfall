import Arithmetic.BookmarkTrace

open Landfall.BookmarkReceiver Landfall.BookmarkTrace

private def requireTrue (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

private def showOpening (s : Opening) : String :=
  s!"a={s.a}  original opening in [{s.lo}, {s.hi})"

private def showPair (s : Handoff String) : String :=
  let p := s.calculation
  s!"{showOpening p.opening}  b={p.b}  log span in [{p.logSpan.lo}, {p.logSpan.hi})  answer={s.winner.getD "undecided"}"

/-- Run only after the public handoff demonstration. These ticks and
coordinates let a verifier check how long the common prefix is ambiguous. -/
private def verifyOpening (first : Nat) : IO Unit := do
  let x := Landfall.HalvingBookmarks.endpoint first 0
  let y := Landfall.HalvingBookmarks.endpoint first 3
  requireTrue (decide (Landfall.HalvingBookmarks.Halves first)) "unwitnessed first bookmark"
  requireTrue (publicPrefix first 3 == [.G, .H, .H]) "different public prefix"
  requireTrue (decide (y < x ∧ x/y = 256/243)) "different ordered ratio"
  let span := x-y
  let answer ← if span < 1/14 then pure "first" else if 7/93 < span then pure "second"
    else throw (IO.userError "witness requires a finer log bound")
  IO.println s!"  arrival {first+1}, G H H: first={x}  second={y}  affine span={span}  larger error={answer}"

def main : IO Unit := do
  let h := start.hear .H
  let hg := h.hear .G
  requireTrue (decide (h.lo = 1 ∧ h.hi = 4/3 ∧ hg.lo = 32/27 ∧ hg.hi = 4/3)) "H G regression"
  IO.println s!"H:   {showOpening h}"
  IO.println s!"H G: {showOpening hg}"
  IO.println "Public run. Bookmark the opening."
  let mut s := start
  for tag in [Landfall.MovePassage.Tag.G, .H, .H] do
    s := s.hear tag
    let name := match tag with | .G => "G" | .H => "H"
    IO.println s!"  {name}: {showOpening s}"
  let active : Handoff String := ⟨"opening", "GHH closing", bookmark s⟩
  requireTrue (active == saved && active.winner.isNone) "handoff record mismatch"
  IO.println s!"  Handoff ({active.first}, {active.second}): {showPair active}"
  let p := saved.calculation
  let afterTag := { p with opening := p.opening.hear .H }
  let ceiling := |p.b - 1| * afterTag.opening.hi
  requireTrue (decide (ceiling = 52/729 ∧ p.logSpan.lo = 19/256 ∧ ceiling < p.logSpan.lo ∧
    afterTag.verdict = .first)) "the fourth tag and the saved log cell must suffice"
  IO.println s!"  Report 4 (H) with the saved log cell gives native span < {ceiling} < {p.logSpan.lo}, so {saved.first} wins."
  let resumed := saved.hear .H
  requireTrue (resumed == active.hear .H && resumed.winner == some "opening") "resumed answer mismatch"
  IO.println s!"  H after handoff: {showPair resumed}"
  requireTrue (decide (ceiling < 1/14 ∧ 2 * 243^14 < (256 : ℕ)^14))
    "fourth-report certificate failed"
  IO.println "  x-bx < 52/729 < 1/14 < log2(256/243), since 2*243^14 < 256^14."
  IO.println "Verifier only. Coordinates on the rooted walk:"
  requireTrue (decide ((256 : ℕ)^93 < 2^7 * 243^93)) "upper log cut failed"
  verifyOpening 10
  verifyOpening 41
