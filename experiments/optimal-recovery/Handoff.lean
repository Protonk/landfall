import Arithmetic.CellMidpoint

/-! The walk by three halves, handed on at tick 12 as one fraction. Every
number is an exact fraction. Each party is a separate function, and its
arguments are everything it is given.

Run from `formal/` after the maintained build:

    lake env lean -DwarningAsError=true --run ../experiments/optimal-recovery/Handoff.lean
-/
namespace Landfall.OptimalRecovery

open CellMidpoint

/-- The producer. It holds the multiplier, multiplies, compares with two and
halves. It returns the carries of ticks 1 through `ticks`. -/
def produce (m : ℚ) (ticks : ℕ) : List ℕ :=
  ((List.range ticks).foldl (fun (state : ℚ × List ℕ) _ =>
    let x := state.1 * m
    if 2 ≤ x then (x / 2, state.2 ++ [1]) else (x, state.2 ++ [0])) (1, [])).2

/-- The verifier. It holds the multiplier and compares each count with an exact power. -/
def countsVerified (m : ℚ) (carries : List ℕ) : Bool :=
  (List.range (carries.length + 1)).all fun n =>
    let count := (carries.take n).sum
    decide ((2 : ℚ) ^ count ≤ m ^ n ∧ m ^ n < 2 ^ (count + 1))

/-- The receiver of carries. It is never given the multiplier. -/
def receive (carries : List ℕ) : ℚ × ℚ := follow (0, 1) 0 carries

/-- Everything that is handed on. -/
structure Packet where
  fraction : ℚ
  tick : ℕ
  deriving DecidableEq

def handOn (carries : List ℕ) : Packet := ⟨report (receive carries), carries.length⟩

/-- The next receiver. Its arguments are the packet and the later carries. -/
def resume (packet : Packet) (later : List ℕ) : ℚ × ℚ :=
  follow (decode packet.fraction) packet.tick later

/-- The receiver's own test that a fraction is the midpoint of a cell. -/
def passes (z : ℚ) : Bool := z.den == 2 * ((decode z).1.den * (decode z).2.den)

/-- The largest error of a report over a cell, read at its two ends. -/
def worst (cell : ℚ × ℚ) (z : ℚ) : ℚ := max |z - cell.1| |z - cell.2|

/-- The exact producer emits the carries that the maintained theorems
`carries_three_halves`, `carries_151_hundredths` and `coarser_handoffs`
establish for the real walk, and the verifier's exact powers confirm them. -/
theorem producer_agrees :
    produce (3/2) 17 = [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] ∧
      produce (151/100) 17 = [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1] ∧
      produce (8/5) 10 = [0, 1, 1, 0, 1, 1, 0, 1, 1, 0] ∧
      produce (7/4) 10 = [0, 1, 1, 1, 1, 0, 1, 1, 1, 1] ∧
      countsVerified (3/2) (produce (3/2) 17) = true ∧
      countsVerified (151/100) (produce (151/100) 17) = true ∧
      countsVerified (8/5) (produce (8/5) 10) = true ∧
      countsVerified (7/4) (produce (7/4) 10) = true := by
  decide +kernel

/-- The loop from carries to a fraction and on to later carries. The next
receiver is given the packet and the carries after tick 12. -/
theorem carries_report_carries :
    let carries := produce (3/2) 17
    let other := produce (151/100) 17
    let packet := handOn (carries.take 12)
    packet = ⟨71/120, 12⟩ ∧ passes packet.fraction = true ∧
      decodeCell packet.fraction = ((7, 12), (3, 5)) ∧
      nextCut packet.fraction = (17, 239/408, 101/170) ∧
      handOn (other.take 12) = packet ∧
      resume packet ((carries.take 16).drop 12) = (7/12, 3/5) ∧
      resume packet (carries.drop 12) = (7/12, 10/17) ∧
      resume packet (other.drop 12) = (10/17, 3/5) ∧
      resume packet (carries.drop 12) = receive carries ∧
      resume packet (other.drop 12) = receive other ∧
      report (resume packet (carries.drop 12)) = 239/408 ∧
      report (resume packet (other.drop 12)) = 101/170 ∧
      worst (7/12, 3/5) (71/120) = 1/120 ∧ worst (7/12, 10/17) (239/408) = 1/408 ∧
      worst (10/17, 3/5) (101/170) = 1/170 := by
  decide +kernel

/-- Three packets tried at tick 10 on the walks by eight fifths and by seven
quarters. The half-width and the binary digit of the midpoint just after the point are the
same on both walks. The exact midpoint differs, and the next cut comes at
tick 13 on one walk and at tick 11 on the other. -/
theorem three_packets :
    let fifths := receive (produce (8/5) 10)
    let quarters := receive (produce (7/4) 10)
    (fifths, quarters) = ((2/3, 7/10), (4/5, 5/6)) ∧
      (worst fifths (report fifths), worst quarters (report quarters)) = (1/60, 1/60) ∧
      (⌊2 * report fifths⌋, ⌊2 * report quarters⌋) = (1, 1) ∧
      (report fifths, report quarters) = (41/60, 49/60) ∧
      ((nextCut (report fifths)).1, (nextCut (report quarters)).1) = (13, 11) ∧
      (decode (41/60), decode (49/60)) = (fifths, quarters) := by
  decide +kernel

/-- The same fraction with the wrong tick. On the walk by 151/100 the report
is `71/120` from tick 12 through tick 16. Told tick 16 in place of 12, the
receiver reads the carry of tick 13 as the carry of tick 17. -/
theorem wrong_tick :
    let other := produce (151/100) 17
    (List.range' 12 5).map (fun n => (handOn (other.take n)).fraction) =
        [71/120, 71/120, 71/120, 71/120, 71/120] ∧
      resume ⟨71/120, 16⟩ ((other.drop 12).take 1) = (7/12, 10/17) ∧
      resume ⟨71/120, 12⟩ (other.drop 12) = (10/17, 3/5) := by
  decide +kernel

/-- After the prefix `1 / (1 + t)`. Sending the tail's best report through
the prefix gives `2/3`. Decoding it to the tail cell, sending the two ends
through and reporting their midpoint gives `3/4`, which decodes to the end
values of the prefix. -/
theorem through_prefix :
    let value (t : ℚ) : ℚ := 1 / (1 + t)
    let tail := decode (1/2)
    let image : ℚ × ℚ := (value tail.2, value tail.1)
    tail = (0, 1) ∧ worst tail (1/2) = 1/2 ∧ worst tail (1/3) = 2/3 ∧
      image = (1/2, 1) ∧ value (1/2) = 2/3 ∧ worst image (2/3) = 1/3 ∧
      report image = 3/4 ∧ value (1/3) = 3/4 ∧ worst image (3/4) = 1/4 ∧
      decode (3/4) = image ∧ (nextCut (3/4)).1 = 3 := by
  decide +kernel

end Landfall.OptimalRecovery

open Landfall Landfall.CellMidpoint Landfall.OptimalRecovery

private def frac (q : ℚ) : String := if q.den = 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

private def cellText (cell : ℚ × ℚ) : String := s!"[{frac cell.1}, {frac cell.2})"

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"failed: {label}"

/-- Take the carries one at a time, printing the cell after each tick. -/
private def narrate (cell : ℚ × ℚ) (tick : ℕ) (carries : List ℕ) : IO (ℚ × ℚ) := do
  let mut current := cell
  let mut n := tick
  for carry in carries do
    current := advance current n carry
    n := n + 1
    IO.println s!"    tick {n}  carry {carry}  cell {cellText current}"
  return current

/-- Reduced multipliers strictly between one and two with denominator at most `bound`. -/
private def multipliers (bound : ℕ) : List ℚ := Id.run do
  let mut out : List ℚ := []
  for v in [2:bound + 1] do
    for u in [v + 1:2 * v] do
      if Nat.gcd u v = 1 then out := out ++ [(u : ℚ) / v]
  return out

def main : IO Unit := do
  let carries := produce (3/2) 17
  let other := produce (151/100) 17
  IO.println "Producer, holding the multiplier 3/2"
  IO.println s!"  carries at ticks 1 to 12: {carries.take 12}"
  check "exact powers confirm the counts" (countsVerified (3/2) carries)
  IO.println "  verifier: each count agrees with an exact power of 3/2"
  IO.println "Receiver of the twelve carries, never given the multiplier"
  let held ← narrate (0, 1) 0 (carries.take 12)
  let packet := handOn (carries.take 12)
  check "receiver of the carries" (held = (7/12, 3/5) ∧ packet = ⟨71/120, 12⟩)
  IO.println s!"  hands on the fraction {frac packet.fraction} and the tick {packet.tick}"
  IO.println "Receiver of the fraction and the tick"
  let z := packet.fraction
  let cell := decode z
  check "the fraction passes the receiver's test" (passes z)
  IO.println s!"  test: denominator {z.den} = 2 * {cell.1.den} * {cell.2.den}"
  IO.println s!"  decoded cell {cellText cell}, worst error 1/{z.den}"
  check "decoded cell" (cell = held ∧ worst cell z = 1 / z.den)
  let (cutTick, leftReport, rightReport) := nextCut z
  IO.println s!"  before any further carry: next cut at tick {cutTick}"
  IO.println s!"    carry 0 there gives report {frac leftReport}, worst error 1/{leftReport.den}"
  IO.println s!"    carry 1 there gives report {frac rightReport}, worst error 1/{rightReport.den}"
  check "next cut" ((cutTick, leftReport, rightReport) = (17, 239/408, 101/170))
  IO.println "  carries of ticks 13 to 17 on the walk by 3/2"
  let ended ← narrate cell packet.tick (carries.drop 12)
  IO.println s!"  report {frac (report ended)}"
  check "walk by 3/2" (ended = (7/12, 10/17) ∧ ended = receive carries ∧
    report ended = leftReport)
  IO.println "  the receiver of all seventeen carries holds the same cell"
  IO.println "  carries of ticks 13 to 17 on the walk by 151/100"
  check "same carries through tick 12" (handOn (other.take 12) = packet)
  check "exact powers confirm the other counts" (countsVerified (151/100) other)
  let otherEnded ← narrate cell packet.tick (other.drop 12)
  IO.println s!"  report {frac (report otherEnded)}"
  check "walk by 151/100" (otherEnded = (10/17, 3/5) ∧ otherEnded = receive other ∧
    report otherEnded = rightReport)
  IO.println "  the receiver of all seventeen carries holds the same cell"
  IO.println "Three packets at tick 10, walks by 8/5 and 7/4"
  let fifths := receive (produce (8/5) 10)
  let quarters := receive (produce (7/4) 10)
  IO.println s!"  cells {cellText fifths} and {cellText quarters}"
  IO.println s!"  half-width alone: {frac (worst fifths (report fifths))} and {frac (worst quarters (report quarters))}"
  IO.println s!"  binary digit of the midpoint just after the point: {⌊2 * report fifths⌋} and {⌊2 * report quarters⌋}"
  IO.println s!"  exact midpoint: {frac (report fifths)} and {frac (report quarters)}"
  IO.println s!"  tick of the next cut: {(nextCut (report fifths)).1} and {(nextCut (report quarters)).1}"
  check "three packets" (worst fifths (report fifths) = worst quarters (report quarters) ∧
    ⌊2 * report fifths⌋ = ⌊2 * report quarters⌋ ∧ report fifths ≠ report quarters ∧
    (nextCut (report fifths)).1 ≠ (nextCut (report quarters)).1 ∧
    decode (report fifths) = fifths ∧ decode (report quarters) = quarters)
  IO.println "The same fraction with the wrong tick, walk by 151/100"
  let misread := resume ⟨71/120, 16⟩ ((other.drop 12).take 1)
  IO.println s!"  told tick 16, one carry later: {cellText misread}"
  IO.println s!"  told tick 12, five carries later: {cellText (resume packet (other.drop 12))}"
  check "wrong tick" (misread = (7/12, 10/17) ∧ resume packet (other.drop 12) = (10/17, 3/5))
  IO.println "After the prefix 1/(1+t)"
  let value (t : ℚ) : ℚ := 1 / (1 + t)
  let tail := decode (1/2)
  let image : ℚ × ℚ := (value tail.2, value tail.1)
  IO.println s!"  tail report 1/2 sent through: {frac (value (1/2))}, worst error {frac (worst image (value (1/2)))}"
  IO.println s!"  tail report 1/2 decoded to the ends {frac tail.1} and {frac tail.2}, both sent through,"
  IO.println s!"    midpoint reported: {frac (report image)}, worst error {frac (worst image (report image))}"
  IO.println s!"  that report decodes to the end values {frac (decode (report image)).1} and {frac (decode (report image)).2}"
  check "through the prefix" (value (1/2) = 2/3 ∧ worst image (2/3) = 1/3 ∧
    report image = 3/4 ∧ worst image (3/4) = 1/4 ∧ decode (3/4) = image)
  -- Every split of every walk in a range, through the maintained definitions.
  let ticks := 48
  let mut splits := 0
  let ms := multipliers 12
  for m in ms do
    let all := produce m ticks
    check s!"exact powers for {frac m}" (countsVerified m all)
    let full := receive all
    for n in [0:ticks + 1] do
      let sent := handOn (all.take n)
      let ends := decodeCell sent.fraction
      check s!"midpoint test, multiplier {frac m}, tick {n}" (passes sent.fraction)
      check s!"cell not yet cut, multiplier {frac m}, tick {n}" (n < ends.1.2 + ends.2.2)
      check s!"round trip, multiplier {frac m}, tick {n}"
        (decode sent.fraction = receive (all.take n))
      check s!"continuation, multiplier {frac m}, tick {n}" (resume sent (all.drop n) = full)
      splits := splits + 1
  IO.println s!"{splits} hand-overs passed: {ms.length} multipliers with denominator at most 12, every tick from 0 to {ticks}."
  IO.println "All checks passed."
