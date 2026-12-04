import Arithmetic.CellMidpoint
import Arithmetic.CarryCells

/-! The receiver of `CarryCells` holds one cell at every tick. Scored by
distance on the stride, the forced report on the strides that reproduce the
counts is the midpoint of that cell. Sent as one fraction, the midpoint
returns the cell, and with the tick and the later carries it gives the
receiver's later cell. `CellMidpoint` proves this for the walk by three halves
handed on at tick 12. Here it holds on every valid stream at every tick from
one. -/
namespace Landfall.CarryCellMidpoint

open SternBrocot CarryCells CellMidpoint MinimaxReport

/-- The midpoint of the receiver's cell at tick `N`, as one rational number. -/
def midpoint (bit : ℕ → Bool) (N : ℕ) : ℚ :=
  (((cell (read bit N)).a : ℚ) / (cell (read bit N)).b +
    ((cell (read bit N)).c : ℚ) / (cell (read bit N)).d) / 2

/-- The integer decoder returns the four integers of the receiver's cell from
that fraction. This holds for every tape, since every cell of the tree has
determinant one. -/
theorem decodeCell_midpoint_read (bit : ℕ → Bool) (N : ℕ) :
    decodeCell (midpoint bit N) =
      ((((cell (read bit N)).a : ℤ), (cell (read bit N)).b),
        (((cell (read bit N)).c : ℤ), (cell (read bit N)).d)) := by
  obtain ⟨det, hb, hd⟩ := unimodular (read bit N)
  exact decodeCell_midpoint det hb hd

/-- On a valid stream, at every tick from one, the worst error of a report
over the strides that reproduce the counts is its distance from the midpoint
plus `1 / (2 * b * d)`. -/
theorem midpoint_within_iff {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool}
    (bits : Produces θ bit) {N : ℕ} (hN : 0 < N) (z τ : ℝ) :
    Within {ρ : ℝ | Reproduces (fun n => ⌊n * θ⌋) N ρ} z τ ↔
      |z - (midpoint bit N : ℝ)| +
        1 / (2 * (((cell (read bit N)).b : ℝ) * (cell (read bit N)).d)) ≤ τ := by
  have set : {ρ : ℝ | Reproduces (fun n => ⌊n * θ⌋) N ρ} =
      Set.Ico (cell (read bit N)).left (cell (read bit N)).right := by
    ext ρ
    exact (candidates unit bits hN ρ).2
  have mid := mediant_mem (read bit N)
  have centre : ((cell (read bit N)).left + (cell (read bit N)).right) / 2 =
      (midpoint bit N : ℝ) := by
    simp only [midpoint, Cell.left, Cell.right]
    push_cast
    rfl
  have radius : ((cell (read bit N)).right - (cell (read bit N)).left) / 2 =
      1 / (2 * (((cell (read bit N)).b : ℝ) * (cell (read bit N)).d)) := by
    rw [width]
    ring
  rw [set, Ico_within_iff (mid.1.trans mid.2), centre, radius]

/-- So the midpoint is the forced report, with error `1 / (2 * b * d)`. -/
theorem midpoint_forced {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool}
    (bits : Produces θ bit) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    Within {ρ : ℝ | Reproduces (fun n => ⌊n * θ⌋) N ρ} z
        (1 / (2 * (((cell (read bit N)).b : ℝ) * (cell (read bit N)).d))) ↔
      z = (midpoint bit N : ℝ) := by
  rw [midpoint_within_iff unit bits hN]
  constructor
  · intro h
    have zero : |z - (midpoint bit N : ℝ)| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    linarith [abs_eq_zero.mp zero]
  · rintro rfl
    simp

/-- The counts through a later tick are reproduced exactly when the counts
through the present tick are and the later carries are yielded. -/
theorem reproduces_add {θ : ℝ} {bit : ℕ → Bool} (bits : Produces θ bit) (ρ : ℝ) :
    ∀ (k : ℕ) {N : ℕ}, 0 < N →
      (Reproduces (fun n => ⌊n * θ⌋) (N + k) ρ ↔
        Reproduces (fun n => ⌊n * θ⌋) N ρ ∧
          Yields ρ N ((List.range' N k).map fun i => (bit i).toNat))
  | 0, N, _ => by simp [Yields]
  | k + 1, N, hN => by
    have ih := reproduces_add bits ρ k (N := N + 1) (Nat.succ_pos N)
    rw [show N + (k + 1) = N + 1 + k by omega, ih, List.range'_succ, List.map_cons]
    simp only [Yields]
    have step := bits N
    constructor
    · rintro ⟨rep, more⟩
      refine ⟨fun n hn le => rep n hn (by omega), ?_, more⟩
      have a := rep (N + 1) (Nat.succ_pos N) le_rfl
      have b := rep N hN (by omega)
      simp only at a b
      rw [a, b]
      exact_mod_cast step
    · rintro ⟨rep, one, more⟩
      refine ⟨fun n hn le => ?_, more⟩
      rcases Nat.lt_or_ge n (N + 1) with lt | ge
      · exact rep n hn (by omega)
      · obtain rfl : n = N + 1 := by omega
        have b := rep N hN le_rfl
        simp only at b ⊢
        rw [one, b]
        exact_mod_cast step.symm

/-- Hand-over at every tick. A receiver given only the midpoint, the tick `N`
and the carries of the next `k` ticks holds exactly the cell that the carry
receiver holds at tick `N + k`. -/
theorem follow_midpoint {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool}
    (bits : Produces θ bit) {N : ℕ} (hN : 0 < N) (k : ℕ) (ρ : ℝ) :
    (((follow (decode (midpoint bit N)) N
          ((List.range' N k).map fun i => (bit i).toNat)).1 : ℝ) ≤ ρ ∧
        ρ < ((follow (decode (midpoint bit N)) N
          ((List.range' N k).map fun i => (bit i).toNat)).2 : ℝ)) ↔
      ρ ∈ Set.Ico (cell (read bit (N + k))).left (cell (read bit (N + k))).right := by
  obtain ⟨det, hb, hd⟩ := unimodular (read bit N)
  have before := (read_cell unit bits N).2.2.2
  have det' : ((cell (read bit N)).b : ℤ) * (cell (read bit N)).c -
      (cell (read bit N)).a * (cell (read bit N)).d = 1 := by
    have e : ((cell (read bit N)).b : ℤ) * (cell (read bit N)).c =
        (cell (read bit N)).a * (cell (read bit N)).d + 1 := by exact_mod_cast det
    linarith
  have report := follow_report (a := (cell (read bit N)).a) (b := (cell (read bit N)).b)
    (c := (cell (read bit N)).c) (d := (cell (read bit N)).d)
    (by exact_mod_cast hb) (by exact_mod_cast hd) det' (n := N) (by exact_mod_cast before)
    ((List.range' N k).map fun i => (bit i).toNat) ρ
  simp only [Int.cast_natCast] at report
  rw [midpoint, ← report, ← (candidates unit bits (Nat.add_pos_left hN k) ρ).2,
    reproduces_add bits ρ k hN, (candidates unit bits hN ρ).2]
  simp only [Set.mem_Ico, Cell.left, Cell.right, and_assoc]

/-- The same on Eve's walk by any multiplier in the binade. -/
theorem walk_follow_midpoint {m : ℝ} (hm : m ∈ Set.Ico 1 2) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (ρ : ℝ) :
    (((follow (decode (midpoint (arrival m) N)) N
          ((List.range' N k).map fun i => (arrival m i).toNat)).1 : ℝ) ≤ ρ ∧
        ρ < ((follow (decode (midpoint (arrival m) N)) N
          ((List.range' N k).map fun i => (arrival m i).toNat)).2 : ℝ)) ↔
      ρ ∈ Set.Ico (cell (read (arrival m) (N + k))).left
        (cell (read (arrival m) (N + k))).right :=
  follow_midpoint (CarryClock.log_mem hm) (arrival_produces hm) hN k ρ

end Landfall.CarryCellMidpoint
