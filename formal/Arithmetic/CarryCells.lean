import Arithmetic.SternBrocot

/-! A receiver for the rate of a carry stream. Time counts physical arrivals.
Only a carry at a mediant's denominator contributes a new address letter. -/

namespace Landfall.CarryCells

open SternBrocot

/-- No fraction strictly inside a unimodular cell has denominator below the mediant's. -/
theorem denominator_bound {I : Cell} (h : I.Unimodular) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (lo : I.left < (p : ℝ) / q) (hi : (p : ℝ) / q < I.right) : I.b + I.d ≤ q := by
  have hb : (0 : ℝ) < I.b := Nat.cast_pos.mpr h.2.1
  have hd : (0 : ℝ) < I.d := Nat.cast_pos.mpr h.2.2
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [Cell.left, div_lt_div_iff₀ hb hq'] at lo
  rw [Cell.right, div_lt_div_iff₀ hq' hd] at hi
  have l : (I.a : ℤ) * q < p * I.b := by exact_mod_cast lo
  have r : p * I.d < (I.c : ℤ) * q := by exact_mod_cast hi
  have det : (I.b : ℤ) * I.c = I.a * I.d + 1 := by exact_mod_cast h.1
  have id : (q : ℤ) = I.d * (p * I.b - I.a * q) + I.b * (I.c * q - p * I.d) := by
    linear_combination -(q : ℤ) * det
  have l' := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ p * I.b - I.a * q by omega)
    (show (0 : ℤ) ≤ I.d by positivity)
  have r' := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ I.c * q - p * I.d by omega)
    (show (0 : ℤ) ≤ I.b by positivity)
  exact_mod_cast (show (I.b : ℤ) + I.d ≤ q by linarith)

/-- Every constraint of denominator below the threshold contains the whole closed cell. -/
theorem slab {I : Cell} (h : I.Unimodular) {θ : ℝ} (inside : θ ∈ Set.Ico I.left I.right)
    {n : ℕ} (hn : 0 < n) (small : n < I.b + I.d) :
    (⌊n * θ⌋ : ℝ) / n ≤ I.left ∧ I.right ≤ ((⌊n * θ⌋ : ℝ) + 1) / n := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have lo : (⌊n * θ⌋ : ℝ) / n ≤ θ := (div_le_iff₀ pos).mpr (by linarith [Int.floor_le (n * θ)])
  have hi : θ < ((⌊n * θ⌋ : ℝ) + 1) / n :=
    (lt_div_iff₀ pos).mpr (by linarith [Int.lt_floor_add_one (n * θ)])
  constructor
  · by_contra! bad
    exact (Nat.not_le_of_lt small) (denominator_bound h hn bad (lo.trans_lt inside.2))
  · by_contra! bad
    have low := inside.1.trans_lt hi
    have no := denominator_bound h (p := ⌊n * θ⌋ + 1) hn
    push_cast at no
    exact (Nat.not_le_of_lt small) (no low bad)

private theorem inside_floor {I : Cell} (h : I.Unimodular) {θ x : ℝ}
    (ht : θ ∈ Set.Ico I.left I.right) (hx : x ∈ Set.Ico I.left I.right)
    {n : ℕ} (hn : 0 < n) (small : n < I.b + I.d) : ⌊n * x⌋ = ⌊n * θ⌋ := by
  have s := slab h ht hn small
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact Int.floor_eq_iff.mpr ⟨by simpa [mul_comm] using (div_le_iff₀ pos).mp (s.1.trans hx.1),
    by simpa [mul_comm] using (lt_div_iff₀ pos).mp (hx.2.trans_le s.2)⟩

/-- The counts at the endpoint denominators attain the two bounds. -/
theorem endpoint_counts {I : Cell} (h : I.Unimodular) {θ : ℝ}
    (ht : θ ∈ Set.Ico I.left I.right) :
    ⌊I.b * θ⌋ = (I.a : ℤ) ∧ ⌊I.d * θ⌋ = (I.c : ℤ) - 1 := by
  have hb : (0 : ℝ) < I.b := Nat.cast_pos.mpr h.2.1
  have hd : (0 : ℝ) < I.d := Nat.cast_pos.mpr h.2.2
  have B : (1 : ℝ) ≤ I.b := by exact_mod_cast h.2.1
  have D : (1 : ℝ) ≤ I.d := by exact_mod_cast h.2.2
  have det : (I.b : ℝ) * I.c = I.a * I.d + 1 := by exact_mod_cast h.1
  have lo := (div_le_iff₀ hb).mp ht.1
  have hi := (lt_div_iff₀ hd).mp ht.2
  change (I.a : ℝ) ≤ θ * I.b at lo
  change θ * I.d < (I.c : ℝ) at hi
  constructor <;> apply Int.floor_eq_iff.mpr <;> push_cast <;> constructor
  · linarith
  · have := mul_lt_mul_of_pos_right hi hb
    apply (mul_lt_mul_iff_left₀ hd).mp
    nlinarith
  · have := mul_le_mul_of_nonneg_right lo hd.le
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith
  · linarith

/-- The producer's promise. Bit zero is the carry on arrival one. -/
def Produces (θ : ℝ) (bit : ℕ → Bool) : Prop :=
  ∀ n : ℕ, ⌊((n : ℝ) + 1) * θ⌋ = ⌊n * θ⌋ + (bit n).toNat

/-- The receiver appends the observed bit at a threshold and waits at all other ticks. -/
def update (w : List Bool) (tick : ℕ) (bit : Bool) : List Bool :=
  if tick = (cell w).b + (cell w).d then w ++ [bit] else w

def read (bit : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => update (read bit n) (n + 1) (bit n)

/-- At the threshold the previous count is the mediant numerator minus one.
The increment itself therefore gives the direction, including a tie to the right. -/
theorem threshold_direction {w : List Bool} {θ : ℝ} {bit : ℕ → Bool} (bits : Produces θ bit)
    (ht : θ ∈ Set.Ico (cell w).left (cell w).right) {n : ℕ}
    (atCut : n + 1 = (cell w).b + (cell w).d) :
    bit n = true ↔ (cell w).mediant ≤ θ := by
  let I := cell w
  have h : I.Unimodular := unimodular w
  have cut : n + 1 = I.b + I.d := atCut
  have mid := h.mediant_mem
  have mn : I.mediant ∈ Set.Ico I.left I.right := ⟨mid.1.le, mid.2⟩
  have pos : 0 < n := by have := h.2; omega
  have eqFloor := inside_floor h ht mn pos (by omega)
  have m0 := (left_mem w).1.trans_lt mid.1
  have m1 := mid.2.trans_le (right_mem w).2
  have den : (0 : ℝ) < (I.b : ℝ) + I.d := by exact_mod_cast (show 0 < I.b + I.d by omega)
  have castCut : (n : ℝ) + 1 = I.b + I.d := by exact_mod_cast cut
  have product : ((n : ℝ) + 1) * I.mediant = (I.a : ℝ) + I.c := by
    rw [castCut, Cell.mediant]
    field_simp
  have prev : ⌊(n : ℝ) * θ⌋ = (I.a : ℤ) + I.c - 1 := by
    rw [← eqFloor, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have inc := bits n
  rw [prev] at inc
  change bit n = true ↔ I.mediant ≤ θ
  rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity), product]
  have test := Int.le_floor (a := ((n : ℝ) + 1) * θ) (z := (I.a : ℤ) + I.c)
  push_cast at test
  rw [← test, inc]
  cases hb : bit n <;> simp

/-- A complete invariant for any slope in the half-open unit interval. -/
theorem read_cell {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool} (bits : Produces θ bit)
    (n : ℕ) :
    let I := cell (read bit n)
    θ ∈ Set.Ico I.left I.right ∧ I.b ≤ max 1 n ∧ I.d ≤ max 1 n ∧ n < I.b + I.d := by
  induction n with
  | zero => simpa [read, cell, Cell.descend, Cell.left, Cell.right, root] using unit
  | succ n ih =>
    dsimp only at ih ⊢
    simp only [read]
    generalize hw : read bit n = w at ih ⊢
    obtain ⟨inside, hb, hd, sum⟩ := ih
    have pos := SternBrocot.pos w
    by_cases cut : n + 1 = (cell w).b + (cell w).d
    · simp only [update, if_pos cut, cell_snoc]
      have direction := threshold_direction bits inside cut
      have ends := (cell w).child_ends
      cases b : bit n
      · have left : θ < (cell w).mediant := lt_of_not_ge (fun le => by simpa [b] using direction.mpr le)
        exact ⟨⟨ends.1.symm ▸ inside.1, ends.2.1.symm ▸ left⟩, by simp [Cell.child]; omega,
          by simp [Cell.child]; omega, by simp [Cell.child]; omega⟩
      · have right := direction.mp b
        exact ⟨⟨ends.2.2.1.symm ▸ right, ends.2.2.2.symm ▸ inside.2⟩,
          by simp [Cell.child]; omega, by simp [Cell.child]; omega, by simp [Cell.child]; omega⟩
    · simp only [update, if_neg cut]
      exact ⟨inside, by omega, by omega, by omega⟩

/-- Actual arrivals, in the zero-based stream consumed by `read`. -/
noncomputable def arrival (m : ℝ) (n : ℕ) : Bool :=
  decide (CarryClock.carry m (CarryClock.orbit m n) = 1)

theorem arrival_produces {m : ℝ} (hm : m ∈ Set.Ico 1 2) :
    Produces (Real.logb 2 m) (arrival m) := by
  intro n
  rw [← Nat.cast_succ, CarryClock.turns_floor hm, CarryClock.turns_floor hm, CarryClock.turns_succ]
  simp only [Nat.cast_add, arrival, CarryClock.carry]
  split_ifs <;> simp

/-- Candidate rates which keep the rooted residual in its allowed closed range. -/
def Fits (C : ℕ → ℤ) (N : ℕ) (ρ : ℝ) : Prop :=
  ∀ n, 0 < n → n ≤ N → n * ρ - C n ∈ Set.Icc (0 : ℝ) 1

/-- Candidate slopes which give all the observed cumulative counts. -/
def Reproduces (C : ℕ → ℤ) (N : ℕ) (ρ : ℝ) : Prop :=
  ∀ n, 0 < n → n ≤ N → ⌊n * ρ⌋ = C n

/-- The two finite extrema, with witnesses at the two endpoint denominators. -/
theorem extrema {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool} (bits : Produces θ bit)
    {N : ℕ} (hN : 0 < N) :
    let I := cell (read bit N)
    IsGreatest {x : ℝ | ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (⌊n * θ⌋ : ℝ) / n = x} I.left ∧
    IsLeast {x : ℝ | ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ((⌊n * θ⌋ : ℝ) + 1) / n = x} I.right := by
  let I := cell (read bit N)
  obtain ⟨ht, hb, hd, cut⟩ := read_cell unit bits N
  rw [max_eq_right hN] at hb hd
  have h : I.Unimodular := unimodular _
  obtain ⟨l, r⟩ := endpoint_counts h ht
  constructor
  · refine ⟨⟨I.b, h.2.1, hb, ?_⟩, ?_⟩
    · rw [l]; simp [I, Cell.left]
    · rintro _ ⟨n, hn, le, rfl⟩
      exact (slab h ht hn (le.trans_lt cut)).1
  · refine ⟨⟨I.d, h.2.2, hd, ?_⟩, ?_⟩
    · rw [r]; simp [I, Cell.right]
    · rintro _ ⟨n, hn, le, rfl⟩
      exact (slab h ht hn (le.trans_lt cut)).2

/-- Exact answers for both queries, for every real candidate. -/
theorem candidates {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool} (bits : Produces θ bit)
    {N : ℕ} (hN : 0 < N) (ρ : ℝ) :
    let I := cell (read bit N)
    (Fits (fun n => ⌊n * θ⌋) N ρ ↔ ρ ∈ Set.Icc I.left I.right) ∧
    (Reproduces (fun n => ⌊n * θ⌋) N ρ ↔ ρ ∈ Set.Ico I.left I.right) := by
  obtain ⟨ht, _, _, cut⟩ := read_cell unit bits N
  obtain ⟨l, r⟩ := extrema unit bits hN
  obtain ⟨b, bp, bn, lb⟩ := l.1
  obtain ⟨d, dp, dn, rd⟩ := r.1
  have B : (0 : ℝ) < b := Nat.cast_pos.mpr bp
  have D : (0 : ℝ) < d := Nat.cast_pos.mpr dp
  constructor
  · constructor
    · intro fits
      have low := (fits b bp bn).1
      have high := (fits d dp dn).2
      exact ⟨lb ▸ (div_le_iff₀ B).mpr (by linarith), rd ▸ (le_div_iff₀ D).mpr (by linarith)⟩
    · intro hx n hn le
      have s := slab (unimodular _) ht hn (le.trans_lt cut)
      have P : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have a := (div_le_iff₀ P).mp (s.1.trans hx.1)
      have b := (le_div_iff₀ P).mp (hx.2.trans s.2)
      constructor <;> linarith
  · constructor
    · intro same
      have a := (Int.floor_eq_iff.mp (same b bp bn)).1
      have z := (Int.floor_eq_iff.mp (same d dp dn)).2
      exact ⟨lb ▸ (div_le_iff₀ B).mpr (by linarith), rd ▸ (lt_div_iff₀ D).mpr (by linarith)⟩
    · intro hx n hn le
      exact inside_floor (unimodular _) ht hx hn (le.trans_lt cut)

/-- An irrational slope lies strictly between the returned rational endpoints. -/
theorem interior {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) (irr : Irrational θ)
    {bit : ℕ → Bool} (bits : Produces θ bit) (N : ℕ) :
    θ ∈ Set.Ioo (cell (read bit N)).left (cell (read bit N)).right := by
  let I := cell (read bit N)
  have ht := (read_cell unit bits N).1
  have ne := irr.ne_rational I.a I.b
  push_cast at ne
  exact ⟨lt_of_le_of_ne ht.1 (Ne.symm ne), ht.2⟩

/-- On a silent tick the bit is predictable from the lower endpoint and elapsed time. -/
theorem silent_bit {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) {bit : ℕ → Bool} (bits : Produces θ bit)
    (n : ℕ) (silent : n + 1 < (cell (read bit n)).b + (cell (read bit n)).d) :
    let x := (cell (read bit n)).left
    ((bit n).toNat : ℤ) = ⌊((n : ℝ) + 1) * x⌋ - ⌊n * x⌋ := by
  obtain ⟨ht, _, _, cut⟩ := read_cell unit bits n
  have hx := (show (cell (read bit n)).left ∈ Set.Ico _ (cell (read bit n)).right
    from ⟨le_rfl, ht.1.trans_lt ht.2⟩)
  have next := inside_floor (unimodular _) ht hx (Nat.zero_lt_succ n) silent
  rw [Nat.cast_succ] at next
  have prev : ⌊(n : ℝ) * (cell (read bit n)).left⌋ = ⌊n * θ⌋ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact inside_floor (unimodular _) ht hx hn cut
  have inc := bits n
  dsimp only
  omega

/-- Strict separation by a rational grid line. Both ends are excluded. -/
def Between (x z y : ℝ) : Prop := x < z ∧ z < y ∨ y < z ∧ z < x

/-- A closed-range failure at this very tick is equivalent to a strict separating grid line. -/
theorem exposure_iff {θ : ℝ} (irr : Irrational θ) (ρ : ℝ) {n : ℕ} (hn : 0 < n) :
    (n * ρ - ⌊n * θ⌋ ∉ Set.Icc (0 : ℝ) 1) ↔ ∃ p : ℤ, Between θ (p / (n : ℝ)) ρ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ne := irr.ne_rational ⌊n * θ⌋ n
  push_cast at ne
  have lo := Int.floor_le ((n : ℝ) * θ)
  have hi := Int.lt_floor_add_one ((n : ℝ) * θ)
  have strict : (⌊n * θ⌋ : ℝ) < n * θ := lt_of_le_of_ne lo (by
    intro eq
    apply ne
    exact (eq_div_iff pos.ne').mpr (by linarith))
  unfold Between
  simp only [lt_div_iff₀ pos, div_lt_iff₀ pos, Set.mem_Icc]
  constructor
  · intro bad
    by_cases low : n * ρ < (⌊n * θ⌋ : ℝ)
    · exact ⟨⌊n * θ⌋, Or.inr ⟨by linarith, by linarith⟩⟩
    · have high : (⌊n * θ⌋ : ℝ) + 1 < n * ρ := by
        by_contra! le
        exact bad ⟨by linarith, by linarith⟩
      refine ⟨⌊n * θ⌋ + 1, Or.inl ?_⟩
      push_cast
      constructor <;> linarith
  · rintro ⟨p, ⟨l, r⟩ | ⟨l, r⟩⟩ good
    · have hp : ⌊n * θ⌋ < p := Int.floor_lt.mpr (by linarith)
      have hp' : (⌊n * θ⌋ : ℝ) + 1 ≤ p := by exact_mod_cast (show ⌊n * θ⌋ + 1 ≤ p by omega)
      linarith [good.2]
    · have hp : p ≤ ⌊n * θ⌋ := Int.le_floor.mpr (by linarith)
      have hp' : (p : ℝ) ≤ ⌊n * θ⌋ := by exact_mod_cast hp
      linarith [good.1]

/-- The least failing tick and the least positive denominator of a strict separator coincide. -/
theorem first_exposure {θ ρ : ℝ} (irr : Irrational θ) (wrong : ρ ≠ θ) :
    ∃ k, IsLeast {n : ℕ | 0 < n ∧ n * ρ - ⌊n * θ⌋ ∉ Set.Icc (0 : ℝ) 1} k ∧
      IsLeast {n : ℕ | 0 < n ∧ ∃ p : ℤ, Between θ (p / (n : ℝ)) ρ} k := by
  classical
  have ex : ∃ n : ℕ, 0 < n ∧ n * ρ - ⌊n * θ⌋ ∉ Set.Icc (0 : ℝ) 1 := by
    by_contra! all
    apply wrong
    apply CarryClock.rate_unique
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h := all n hn
      have a := Int.floor_le ((n : ℝ) * θ)
      have b := Int.lt_floor_add_one ((n : ℝ) * θ)
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
  have same : {n : ℕ | 0 < n ∧ n * ρ - ⌊n * θ⌋ ∉ Set.Icc (0 : ℝ) 1} =
      {n : ℕ | 0 < n ∧ ∃ p : ℤ, Between θ (p / (n : ℝ)) ρ} := by
    ext n
    exact and_congr_right fun hn => exposure_iff irr ρ hn
  refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩, ?_⟩
  rw [← same]
  exact ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩

/-- When the mediant separates a candidate endpoint from the slope, it is the first
    separator. This is the denominator argument for consecutive convergents. -/
theorem mediant_first {I : Cell} (h : I.Unimodular) {θ ρ : ℝ}
    (ht : θ ∈ Set.Icc I.left I.right) (hr : ρ ∈ Set.Icc I.left I.right)
    (cut : Between θ I.mediant ρ) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ p : ℤ, Between θ (p / (n : ℝ)) ρ} (I.b + I.d) := by
  constructor
  · refine ⟨by have := h.2; omega, (I.a : ℤ) + I.c, ?_⟩
    push_cast
    exact cut
  · rintro n ⟨hn, p, ⟨lo, hi⟩ | ⟨lo, hi⟩⟩
    · exact denominator_bound h hn (ht.1.trans_lt lo) (hi.trans_le hr.2)
    · exact denominator_bound h hn (hr.1.trans_lt lo) (hi.trans_le ht.2)

end Landfall.CarryCells
