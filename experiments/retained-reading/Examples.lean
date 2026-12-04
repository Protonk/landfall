import Arithmetic.AffinePower

/-! Finite encounters at five bits and an independent grid check of the dyadic program. -/
namespace Landfall.RetainedReading

private def ratioIndex (r : ℚ) (p : ℕ) : ℕ :=
  Reader.address (Pulse.word Pulse.squareStep p r)

/-- Intersect the arrival cell with the displacement cell from each actual tie.
A window admits an arrival exactly when its lower bound is below its upper bound. -/
private def window (p : ℕ) (y : ℚ) (ties : List (ℚ × ℚ)) : ℚ × ℚ :=
  let unit : ℚ := 1 / 2^p
  let cell := ratioIndex y p * unit
  ties.foldl (fun (lo, hi) (x, held) =>
    let fromTie := held + ratioIndex (y / x) p * unit
    (max lo fromTie, min hi (fromTie + unit))) (cell, cell + unit)

private def midpoint (bounds : ℚ × ℚ) : ℚ := (bounds.1 + bounds.2) / 2

private structure Cursor where
  numerator : ℕ
  depth : ℕ
  placed : ℚ

/-- A zero holds the numerical mark. On a one the two cells overlap in positive
width for the root or an interior mark reached by this program. -/
private def tick (p : ℕ) (c : Cursor) (bit : Bool) : Cursor :=
  let depth := c.depth + 1
  let a := 2 * c.numerator + bit.toNat
  let oldPoint := (c.numerator : ℚ) / 2 ^ c.depth
  let newPoint := (a : ℚ) / 2 ^ depth
  let arrival := if bit then midpoint (window p newPoint [(oldPoint, c.placed)]) else c.placed
  ⟨a, depth, arrival⟩

private def placed (p : ℕ) (bits : List Bool) : ℚ :=
  (bits.foldl (tick p) ⟨1, 0, 0⟩).placed

private abbrev short : List Bool := [false, true, true]

/-- Measure both individual advances and their total in the original midpoint run. -/
theorem older_tie_trace :
    let q₃ := placed 5 short
    let q₄ := placed 5 (short ++ [true])
    let q₅ := placed 5 (short ++ [true, true])
    (q₃, q₄, q₅) = (59/128, 135/256, 279/512) ∧
      [⌊32*q₃⌋, ⌊32*q₄⌋, ⌊32*q₅⌋] = [14, 16, 17] ∧
      [ratioIndex (11/8) 5, ratioIndex (23/16) 5, ratioIndex (47/32) 5] = [14, 16, 17] ∧
      [q₄-q₃, q₅-q₄, q₅-q₃] = [17/256, 9/512, 43/512] ∧
      [⌊32*(q₄-q₃)⌋, ⌊32*(q₅-q₄)⌋, ⌊32*(q₅-q₃)⌋] = [2, 0, 2] ∧
      [ratioIndex (23/22) 5, ratioIndex (47/46) 5, ratioIndex (47/44) 5] = [2, 0, 3] ∧
      8 * 44^32 < (47 : ℕ)^32 ∧ (47 : ℕ)^32 < 16 * 44^32 := by decide +kernel

/-- One new arrival must be compatible with both already-issued marks. -/
theorem repair_at_five :
    let q₃ := placed 5 short
    let q₄ := placed 5 (short ++ [true])
    let earlier := [(1, 0), (5/4, placed 5 [false, true]), (11/8, q₃), (23/16, q₄)]
    let allowed := window 5 (47/32) earlier
    let q₅ := midpoint allowed
    window 5 (47/32) [(23/16, q₄)] = (272/512, 286/512) ∧
      (q₃ + 3/32, q₃ + 4/32) = (284/512, 300/512) ∧
      allowed = (284/512, 286/512) ∧ q₅ = 285/512 ∧
      (q₅-q₄, q₅-q₃) = (15/512, 49/512) ∧
      [⌊32*q₅⌋, ⌊32*(q₅-q₄)⌋, ⌊32*(q₅-q₃)⌋] = [17, 0, 3] := by
  decide +kernel

/-- The repaired run's distinct ties in order of normalized native powers.
Their placed offsets in cell units leave room between every two successive keys. -/
theorem repaired_order :
    let ties : List (ℚ × ℕ × ℚ) := [(1, 0, 0), (5/4, 10, 21/64), (11/8, 14, 59/128),
      (47/32, 17, 285/512), (23/16, 16, 135/256)]
    let keys := ties.map fun (x, k, _) => x^32 / 2^k
    let offsets := ties.map fun (_, k, q) => 32*q - k
    (keys ++ [2]).Pairwise (· < ·) ∧ offsets = [0, 1/2, 3/4, 13/16, 7/8] := by
  decide +kernel

/-- On this one run a retained occurrence is indexed by its depth. Commit the
advance before selecting the reference. Depths zero and one keep distinct entries. -/
theorem choice_after_arrival :
    let tape := short ++ [true, true, true, true]
    let point (depth : ℕ) : ℚ :=
      let w := tape.take depth
      1 + (Reader.address w : ℚ) / 2 ^ w.length
    let throughFour := (List.range 5).map fun d => (point d, placed 5 (tape.take d))
    let q₅ := midpoint (window 5 (point 5) throughFour)
    let throughFive := throughFour ++ [(point 5, q₅)]
    let q₆ := midpoint (window 5 (point 6) throughFive)
    let kept := throughFive ++ [(point 6, q₆)]
    let y := point 7
    let advance := midpoint (window 5 y kept) - q₆
    let arrival := q₆ + advance
    let report (tie : ℚ × ℚ) :=
      let displacement := arrival - tie.2
      (displacement, ⌊32 * displacement⌋)
    -- On a repeated point word Dido asks for the distance since the first move.
    let choice : ℕ := if ⌊32 * arrival⌋ = ⌊32 * q₆⌋ then 2 else 6
    (y, q₅, q₆, advance, arrival) = (191/128, 285/512, 73/128, 3/256, 149/256) ∧
      (⌊32 * q₆⌋, ⌊32 * arrival⌋, choice) = (18, 18, 2) ∧
      (kept[choice]?).map report = some (65/256, 8) ∧
      kept.map report = [(149/256, 18), (149/256, 18), (65/256, 8), (31/256, 3),
        (7/128, 1), (13/512, 0), (3/256, 0)] ∧
      ∀ i : Fin kept.length, let tie := kept.get i
        (report tie).2 = (ratioIndex (y / tie.1) 5 : ℤ) := by
  decide +kernel

end Landfall.RetainedReading

namespace Landfall.AffinePower

theorem affine_tie_at_011 : ⌊32 * mark 5 11 3⌋ = 14 ∧ mark 5 11 3 < 59/128 := by decide +kernel

end Landfall.AffinePower

open Landfall in
/-- Independent finite check against the maintained rational squaring reader. -/
def main : IO Unit := do
  let depth := 6
  let size := 2 ^ depth
  let mut count := 0
  for p in [1:7] do
    let marks := (Array.range size).map fun j => AffinePower.mark p (size + j) depth
    for i in [:size] do
      for j in [i:size] do
        let ratio := ((size + j : ℕ) : ℚ) / (size + i : ℕ)
        let expected := Reader.address (Pulse.word Pulse.squareStep p ratio)
        let measured := ⌊(2 : ℚ)^p * (marks[j]! - marks[i]!)⌋
        unless measured = (expected : ℤ) do
          throw <| IO.userError s!"p={p}, addresses {i},{j}: measured {measured}, expected {expected}"
        count := count + 1
  IO.println s!"{count} ordered-pair comparisons passed (depth 6, precisions 1 through 6)."
