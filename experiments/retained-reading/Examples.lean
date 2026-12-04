import Arithmetic.RatioRecord
import Arithmetic.ReleaseRegister

/-! Scratch checks for the numerical extension from a retained reading. -/
namespace Landfall.RetainedReading

/-- Endpoint and displacement cells, in units of one output cell. The possible carry
comes from adding the true old reading and the true displacement. -/
theorem overlap_iff {old next step held : ℝ} (lo : old ≤ held) (hi : held < old + 1)
    (carry : next = old + step ∨ next = old + step + 1) :
    max next (held + step) < min (next + 1) (held + step + 1) ↔
      next = old + step ∨ old < held := by
  rcases carry with h | h <;> subst next
  · constructor
    · exact fun _ => Or.inl rfl
    · intro _
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · constructor
    · intro overlap
      have edge := (lt_min_iff.mp (max_lt_iff.mp overlap).1).2
      exact Or.inr (by linarith)
    · rintro (impossible | inside)
      · linarith
      · simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Index of the requested p-bit word at the named dyadic a / 2^n in [1,2). -/
def pointIndex (a n p : ℕ) : ℕ :=
  (a ^ (2 ^ p)).log2 - n * 2 ^ p

theorem pointIndex_bounds (a n p : ℕ) (lo : 2 ^ n ≤ a) :
    let T := 2 ^ p
    let k := pointIndex a n p
    2 ^ (n * T + k) ≤ a ^ T ∧ a ^ T < 2 ^ (n * T + k + 1) := by
  let T := 2 ^ p
  have ha : 0 < a := (by positivity : 0 < 2 ^ n).trans_le lo
  have pos := (pow_pos ha T).ne'
  have shift : n * T ≤ (a ^ T).log2 := (Nat.le_log2 pos).2 (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left lo T)
  have index : n * T + pointIndex a n p = (a ^ T).log2 := by
    change n * T + ((a ^ T).log2 - n * T) = _
    omega
  change 2 ^ (n * T + pointIndex a n p) ≤ a ^ T ∧ a ^ T < 2 ^ (n * T + pointIndex a n p + 1)
  rw [index]
  exact ⟨(Nat.le_log2 pos).1 le_rfl, lt_of_not_ge (fun h => by
    have := (Nat.le_log2 pos).2 h
    omega)⟩

def pointWord (a n p : ℕ) : List Bool :=
  let index := pointIndex a n p
  (List.range p).reverse.map index.testBit

example : pointWord 1 0 5 = List.replicate 5 false ∧
    pointWord 11 3 1 = [false] ∧ pointWord 44 5 5 = [false, true, true, true, false] := by
  decide +kernel

private def ratioIndex (r : ℚ) (p : ℕ) : ℕ :=
  Reader.address (Pulse.word Pulse.squareStep p r)

private structure Cursor where
  numerator : ℕ
  depth : ℕ
  placed : ℚ

/-- A zero holds the numerical mark. On a one the two cells overlap in positive
width for the root or an interior mark reached by this program. -/
private def tick (p : ℕ) (c : Cursor) (bit : Bool) : Cursor :=
  let depth := c.depth + 1
  let a := 2 * c.numerator + bit.toNat
  if bit then
    let unit : ℚ := 1 / 2 ^ p
    let ratio := (a : ℚ) / (2 * c.numerator)
    let endpoint := pointIndex a depth p * unit
    let relative := ratioIndex ratio p * unit
    let low := max endpoint (c.placed + relative)
    let high := min (endpoint + unit) (c.placed + relative + unit)
    ⟨a, depth, (low + high) / 2⟩
  else ⟨a, depth, c.placed⟩

private def placed (p : ℕ) (bits : List Bool) : ℚ :=
  (bits.foldl (tick p) ⟨1, 0, 0⟩).placed

private abbrev short : List Bool := [false, true, true]
private abbrev padded : List Bool := short ++ [false, false]

theorem five_bit_indices :
    [pointIndex 11 3 5, pointIndex 44 5 5, pointIndex 23 4 5, pointIndex 89 6 5,
     ratioIndex (23/22) 5, ratioIndex (89/88) 5] = [14, 14, 16, 15, 2, 0] := by
  decide +kernel

theorem placed_trace :
    placed 5 [false, true] = 21/64 ∧
    placed 5 short = 59/128 ∧ placed 5 padded = 59/128 ∧
    placed 5 (short ++ [true]) = 135/256 ∧ placed 5 (padded ++ [true]) = 123/256 := by
  decide +kernel

theorem correction_comparisons :
    8 * 89^64 < (92 : ℕ)^64 ∧ 2 * 88^64 < (89 : ℕ)^64 := by decide +kernel

/-- The existing zero-charge layer-five installation on the padded run. -/
theorem affine_tie :
    let M := SixBit.register false false
    Release.endpoints M ReleaseRegister.fullGate (fun _ _ _ => 0) 0 M.start 0
      (padded ++ [true]) = some ⟨3/8, 25/64, 5⟩ := by
  let M := SixBit.register false false
  have live : Release.Live M ReleaseRegister.fullGate padded :=
    Release.live_at_layer M (fun _ => 5) padded 5 (by decide)
  change Release.endpoints M _ _ _ _ _ _ = _
  rw [Release.armed_endpoints (fun _ _ _ => 0) live (k := 5) (by rfl)]
  norm_num [Pulse.logEstimate, ReadingPair.mark, SquareCarry.edge, Reader.address,
    Reader.run, padded, short, List.foldl, Bool.toNat]

theorem affine_deliveries :
    let M := SixBit.register false false
    let send := Release.run M ReleaseRegister.fullGate (fun _ _ _ => 0)
    send (short ++ [true]) = none ∧ send (padded ++ [true]) = some (1/64, 5) := by
  constructor
  · rw [Release.run_eq_scan]
    rfl
  · unfold Release.run
    rw [affine_tie]
    norm_num [Release.EndpointRecord.output]

/-- Measure both individual advances and their total in the original midpoint run. -/
theorem older_tie_trace :
    let q₃ := placed 5 short
    let q₄ := placed 5 (short ++ [true])
    let q₅ := placed 5 (short ++ [true, true])
    (q₃, q₄, q₅) = (59/128, 135/256, 279/512) ∧
      [⌊32*q₃⌋, ⌊32*q₄⌋, ⌊32*q₅⌋] = [14, 16, 17] ∧
      [q₄-q₃, q₅-q₄, q₅-q₃] = [17/256, 9/512, 43/512] ∧
      [⌊32*(q₄-q₃)⌋, ⌊32*(q₅-q₄)⌋, ⌊32*(q₅-q₃)⌋] = [2, 0, 2] ∧
      [ratioIndex (23/22) 5, ratioIndex (47/46) 5, ratioIndex (47/44) 5] = [2, 0, 3] ∧
      8 * 44^32 < (47 : ℕ)^32 ∧ (47 : ℕ)^32 < 16 * 44^32 := by decide +kernel

/-- Intersect the arrival cell with the displacement cell from each actual tie.
A window admits an arrival exactly when its lower bound is below its upper bound. -/
private def window (p : ℕ) (y : ℚ) (ties : List (ℚ × ℚ)) : ℚ × ℚ :=
  let unit : ℚ := 1 / 2^p
  let cell := ratioIndex y p * unit
  ties.foldl (fun (lo, hi) (x, held) =>
    let fromTie := held + ratioIndex (y / x) p * unit
    (max lo fromTie, min hi (fromTie + unit))) (cell, cell + unit)

private def midpoint (bounds : ℚ × ℚ) : ℚ := (bounds.1 + bounds.2) / 2

/-- Start with all distinct earlier ties of the original run. Every later
midpoint below is taken from the intersection against the very marks issued. -/
theorem retained_windows :
    let q₃ := placed 5 short
    let q₄ := placed 5 (short ++ [true])
    let earlier := [(1, 0), (5/4, placed 5 [false, true]), (11/8, q₃), (23/16, q₄)]
    let atFive := window 5 (47/32) earlier
    let q₅ := midpoint atFive
    let ties := (47/32, q₅) :: earlier
    let atSix := window 5 (95/64) ties
    let q₆ := midpoint atSix
    let atSeven := window 5 (191/128) ((95/64, q₆) :: ties)
    -- On the other branch a zero keeps the mark. Its repeated tie adds the same constraint.
    let afterZeroOne := window 5 (189/128) ((47/32, q₅) :: ties)
    window 5 (47/32) [(23/16, q₄)] = (272/512, 286/512) ∧
      (q₃ + 3/32, q₃ + 4/32) = (284/512, 300/512) ∧
      atFive = (284/512, 286/512) ∧ q₅ = 285/512 ∧
      (q₅-q₄, q₅-q₃) = (15/512, 49/512) ∧
      [⌊32*q₅⌋, ⌊32*(q₅-q₄)⌋, ⌊32*(q₅-q₃)⌋] = [17, 0, 3] ∧
      atSix = (9/16, 37/64) ∧ q₆ = 73/128 ∧
      atSeven = (37/64, 75/128) ∧ midpoint atSeven = 149/256 ∧
      afterZeroOne = (143/256, 9/16) ∧ midpoint afterZeroOne = 287/512 := by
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
