import Arithmetic.MinimaxReport
import Arithmetic.CarryClock

/-! A cell lies between two fractions `a/b < c/d` with `b * c - a * d = 1`.
Its midpoint, sent as one reduced fraction `u/v`, returns both ends as
`(u - 1)/v` and `(u + 1)/v`, and `1/v` is the half-width. A count of
halvings at tick `n` cuts a cell only at `n = b + d`, where it keeps one side
of the mediant. The walk by three halves is followed through tick 17 with
the report handed on at tick 12. -/
namespace Landfall.CellMidpoint

open MinimaxReport

/-- From a reduced fraction `u/v`, the fractions `(u - 1)/v` and `(u + 1)/v`. -/
def decode (z : ℚ) : ℚ × ℚ :=
  (((z.num - 1 : ℤ) : ℚ) / (z.den : ℚ), ((z.num + 1 : ℤ) : ℚ) / (z.den : ℚ))

/-- Lowest terms of `n / v`, by one greatest common divisor and two divisions. -/
def lowestTerms (n : ℤ) (v : ℕ) : ℤ × ℕ := (n / (Int.gcd n v : ℤ), v / Int.gcd n v)

/-- The same decoding on integers. It reads the numerator and denominator of
the fraction received and returns the two ends in lowest terms. -/
def decodeCell (z : ℚ) : (ℤ × ℕ) × (ℤ × ℕ) :=
  (lowestTerms (z.num - 1) z.den, lowestTerms (z.num + 1) z.den)

private theorem lowestTerms_eq (n : ℤ) {v : ℕ} (hv : v ≠ 0) :
    lowestTerms n v = (((n : ℚ) / v).num, ((n : ℚ) / v).den) := by
  rw [← Rat.mkRat_eq_div, Rat.num_mkRat, Rat.den_mkRat, if_neg hv, if_neg hv]
  simp [lowestTerms, Int.gcd, Nat.gcd_comm]

/-- The integer decoding gives the numerators and denominators of the rational one. -/
theorem decodeCell_eq (z : ℚ) :
    decodeCell z =
      (((decode z).1.num, (decode z).1.den), ((decode z).2.num, (decode z).2.den)) := by
  simp only [decodeCell, decode, lowestTerms_eq _ z.den_nz]

/-- Whatever fraction arrives, it is the midpoint of the pair it decodes to,
and the half-width of that pair is one over its denominator. -/
theorem decode_spec (z : ℚ) :
    ((decode z).1 + (decode z).2) / 2 = z ∧ ((decode z).2 - (decode z).1) / 2 = 1 / z.den := by
  have self : (z.num : ℚ) / z.den = z := Rat.num_div_den z
  constructor
  · have sum : ((z.num - 1 : ℤ) : ℚ) / z.den + ((z.num + 1 : ℤ) : ℚ) / z.den =
        2 * ((z.num : ℚ) / z.den) := by
      push_cast
      ring
    simp only [decode]
    rw [sum, self]
    ring
  · simp only [decode]
    push_cast
    ring

section Cell

variable {a b c d : ℤ}

/-- The midpoint's numerator and denominator have no common factor. -/
theorem midpoint_coprime (det : b * c - a * d = 1) :
    IsCoprime (a * d + b * c) (2 * (b * d)) :=
  ⟨a * d + b * c, -(2 * (a * c)), by linear_combination (b * c - a * d + 1) * det⟩

private theorem midpoint_fraction (hb : 0 < b) (hd : 0 < d) :
    ((a : ℚ) / b + c / d) / 2 = ((a * d + b * c : ℤ) : ℚ) / ((2 * (b * d) : ℤ) : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  rw [div_add_div _ _ hb' hd', div_div]
  congr 1
  ring

/-- In lowest terms the midpoint is `(a * d + b * c) / (2 * b * d)`. -/
theorem midpoint_num (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    (((a : ℚ) / b + c / d) / 2).num = a * d + b * c := by
  rw [midpoint_fraction hb hd]
  exact Rat.num_div_eq_of_coprime (mul_pos two_pos (mul_pos hb hd))
    (Int.isCoprime_iff_gcd_eq_one.mp (midpoint_coprime det))

theorem midpoint_den (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    ((((a : ℚ) / b + c / d) / 2).den : ℤ) = 2 * (b * d) := by
  rw [midpoint_fraction hb hd]
  exact Rat.den_div_eq_of_coprime (mul_pos two_pos (mul_pos hb hd))
    (Int.isCoprime_iff_gcd_eq_one.mp (midpoint_coprime det))

/-- Each end of a cell is already in lowest terms. -/
theorem ends_reduced (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    ((a : ℚ) / b).num = a ∧ (((a : ℚ) / b).den : ℤ) = b ∧
      ((c : ℚ) / d).num = c ∧ (((c : ℚ) / d).den : ℤ) = d := by
  have left : IsCoprime a b := ⟨-d, c, by linear_combination det⟩
  have right : IsCoprime c d := ⟨b, -a, by linear_combination det⟩
  exact ⟨Rat.num_div_eq_of_coprime hb (Int.isCoprime_iff_gcd_eq_one.mp left),
    Rat.den_div_eq_of_coprime hb (Int.isCoprime_iff_gcd_eq_one.mp left),
    Rat.num_div_eq_of_coprime hd (Int.isCoprime_iff_gcd_eq_one.mp right),
    Rat.den_div_eq_of_coprime hd (Int.isCoprime_iff_gcd_eq_one.mp right)⟩

/-- The half-width of a cell, and the same number read from the report's denominator. -/
theorem radius (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    ((c : ℚ) / d - a / b) / 2 = 1 / (2 * (b * d)) ∧
      ((c : ℚ) / d - a / b) / 2 = 1 / ((((a : ℚ) / b + c / d) / 2).den : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have detQ : (b : ℚ) * c - a * d = 1 := by exact_mod_cast det
  have den : ((((a : ℚ) / b + c / d) / 2).den : ℚ) = 2 * (b * d) := by
    exact_mod_cast midpoint_den hb hd det
  have half : ((c : ℚ) / d - a / b) / 2 = 1 / (2 * (b * d)) := by
    rw [div_sub_div _ _ hd' hb', div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd' hb') two_ne_zero)
        (mul_ne_zero two_ne_zero (mul_ne_zero hb' hd'))]
    linear_combination (2 * ((b : ℚ) * d)) * detQ
  exact ⟨half, by rw [den, half]⟩

/-- The receiver's decoding returns both ends of the cell. Its only input is the midpoint. -/
theorem decode_midpoint (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    decode (((a : ℚ) / b + c / d) / 2) = ((a : ℚ) / b, (c : ℚ) / d) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have detQ : (b : ℚ) * c - a * d = 1 := by exact_mod_cast det
  have den : ((((a : ℚ) / b + c / d) / 2).den : ℚ) = 2 * (b * d) := by
    exact_mod_cast midpoint_den hb hd det
  have two : (2 * ((b : ℚ) * d)) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hb' hd')
  unfold decode
  rw [midpoint_num hb hd det, den]
  refine Prod.ext ?_ ?_
  · show ((a * d + b * c - 1 : ℤ) : ℚ) / (2 * ((b : ℚ) * d)) = a / b
    rw [div_eq_div_iff two hb']
    push_cast
    linear_combination (b : ℚ) * detQ
  · show ((a * d + b * c + 1 : ℤ) : ℚ) / (2 * ((b : ℚ) * d)) = c / d
    rw [div_eq_div_iff two hd']
    push_cast
    linear_combination (-(d : ℚ)) * detQ

end Cell

/-- The integer decoding returns the four integers of the cell. -/
theorem decodeCell_ends {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    let cell := decodeCell (((a : ℚ) / b + c / d) / 2)
    cell.1.1 = a ∧ (cell.1.2 : ℤ) = b ∧ cell.2.1 = c ∧ (cell.2.2 : ℤ) = d := by
  intro cell
  have h : cell = _ := decodeCell_eq _
  rw [decode_midpoint hb hd det] at h
  rw [h]
  exact ends_reduced hb hd det

/-- The same round trip on natural numbers, in the shape `b * c = a * d + 1`
with both denominators positive. -/
theorem decodeCell_midpoint {a b c d : ℕ} (det : b * c = a * d + 1) (hb : 0 < b) (hd : 0 < d) :
    decodeCell (((a : ℚ) / b + c / d) / 2) = (((a : ℤ), b), ((c : ℤ), d)) := by
  have det' : (b : ℤ) * c - a * d = 1 := by
    have h : (b : ℤ) * c = a * d + 1 := by exact_mod_cast det
    linarith
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨n1, d1, n2, d2⟩ := decodeCell_ends hb' hd' det'
  simp only [Int.cast_natCast] at n1 d1 n2 d2
  refine Prod.ext (Prod.ext n1 ?_) (Prod.ext n2 ?_)
  · exact_mod_cast d1
  · exact_mod_cast d2

/-- The receiver's own test. The decoded pair has determinant one exactly when
its two denominators multiply to half the denominator received. -/
theorem decode_det_iff (z : ℚ) :
    ((decode z).1.den : ℤ) * (decode z).2.num - (decode z).1.num * (decode z).2.den = 1 ↔
      z.den = 2 * ((decode z).1.den * (decode z).2.den) := by
  set l := (decode z).1 with hl
  set r := (decode z).2 with hr
  have zden : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  have lden : (l.den : ℚ) ≠ 0 := by exact_mod_cast l.den_nz
  have rden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have width : (r.num : ℚ) / r.den - (l.num : ℚ) / l.den = 2 / z.den := by
    rw [Rat.num_div_den, Rat.num_div_den]
    have h := (decode_spec z).2
    rw [← hl, ← hr] at h
    linear_combination 2 * h
  have cross : ((l.den : ℚ) * r.num - l.num * r.den) * z.den = 2 * (l.den * r.den) := by
    rw [div_sub_div _ _ rden lden, div_eq_div_iff (mul_ne_zero rden lden) zden] at width
    linear_combination width
  have crossZ : ((l.den : ℤ) * r.num - l.num * r.den) * z.den = 2 * ((l.den : ℤ) * r.den) := by
    exact_mod_cast cross
  constructor
  · intro h
    rw [h, one_mul] at crossZ
    exact_mod_cast crossZ
  · intro h
    have zpos : (z.den : ℤ) ≠ 0 := by exact_mod_cast z.den_nz
    apply mul_right_cancel₀ zpos
    rw [crossZ, one_mul]
    exact_mod_cast h.symm

/-- The fractions that pass the test are exactly the midpoints of cells. -/
theorem midpoint_iff (z : ℚ) :
    z.den = 2 * ((decode z).1.den * (decode z).2.den) ↔
      ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ b * c - a * d = 1 ∧ z = ((a : ℚ) / b + c / d) / 2 := by
  constructor
  · intro h
    refine ⟨(decode z).1.num, (decode z).1.den, (decode z).2.num, (decode z).2.den,
      by exact_mod_cast (decode z).1.den_pos, by exact_mod_cast (decode z).2.den_pos,
      (decode_det_iff z).mpr h, ?_⟩
    have mid := (decode_spec z).1
    push_cast
    rw [Rat.num_div_den, Rat.num_div_den, mid]
  · rintro ⟨a, b, c, d, hb, hd, det, rfl⟩
    obtain ⟨-, d1, -, d2⟩ := ends_reduced hb hd det
    have den := midpoint_den hb hd det
    rw [decode_midpoint hb hd det]
    have goal : ((((a : ℚ) / b + c / d) / 2).den : ℤ) =
        2 * ((((a : ℚ) / b).den : ℤ) * (((c : ℚ) / d).den : ℤ)) := by
      rw [den, d1, d2]
    exact_mod_cast goal

section Cell

variable {a b c d : ℤ}

/-- Over the slopes of a cell, closed on the left and open on the right, the
worst error of a report is its distance from the midpoint plus `1 / (2 * b * d)`. -/
theorem cell_within_iff (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) (z τ : ℝ) :
    Within (Set.Ico ((a : ℝ) / b) (c / d)) z τ ↔
      |z - ((a : ℝ) / b + c / d) / 2| + 1 / (2 * ((b : ℝ) * d)) ≤ τ := by
  have width : ((c : ℝ) / d - a / b) / 2 = 1 / (2 * ((b : ℝ) * d)) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (radius hb hd det).1
    push_cast at h
    exact h
  have bR : (0 : ℝ) < b := by exact_mod_cast hb
  have dR : (0 : ℝ) < d := by exact_mod_cast hd
  have pos : (0 : ℝ) < 1 / (2 * ((b : ℝ) * d)) := by positivity
  rw [Ico_within_iff (by linarith), width]

/-- A fraction strictly inside a cell has denominator at least `b + d`. -/
theorem denominator_inside (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) {k n : ℤ}
    (lo : n * a < k * b) (hi : k * d < n * c) : b + d ≤ n := by
  have h1 : 1 ≤ k * b - n * a := by linarith
  have h2 : 1 ≤ n * c - k * d := by linarith
  have key : n = b * (n * c - k * d) + d * (k * b - n * a) := by
    linear_combination (-n) * det
  have e1 := mul_le_mul_of_nonneg_left h2 hb.le
  have e2 := mul_le_mul_of_nonneg_left h1 hd.le
  linarith

/-- Below tick `b + d` every slope of the cell has the count of its left end. -/
theorem count_determined (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) {ρ : ℝ}
    (lo : (a : ℝ) / b ≤ ρ) (hi : ρ < c / d) {n : ℕ} (hn : (n : ℤ) < b + d) :
    ⌊(n : ℝ) * ρ⌋ = ⌊(n : ℝ) * ((a : ℝ) / b)⌋ := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · simp
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr pos
  have bR : (0 : ℝ) < b := by exact_mod_cast hb
  have dR : (0 : ℝ) < d := by exact_mod_cast hd
  apply le_antisymm
  · by_contra h
    push Not at h
    have above : (⌊(n : ℝ) * ((a : ℝ) / b)⌋ : ℝ) + 1 ≤ ⌊(n : ℝ) * ρ⌋ := by exact_mod_cast h
    have i1 : (n : ℤ) * a < ⌊(n : ℝ) * ρ⌋ * b := by
      have h1 : (n : ℝ) * ((a : ℝ) / b) < ⌊(n : ℝ) * ρ⌋ :=
        lt_of_lt_of_le (Int.lt_floor_add_one _) above
      rw [← mul_div_assoc, div_lt_iff₀ bR] at h1
      exact_mod_cast h1
    have i2 : ⌊(n : ℝ) * ρ⌋ * d < (n : ℤ) * c := by
      have h2 : (⌊(n : ℝ) * ρ⌋ : ℝ) < n * ((c : ℝ) / d) :=
        lt_of_le_of_lt (Int.floor_le _) (mul_lt_mul_of_pos_left hi n0)
      rw [← mul_div_assoc, lt_div_iff₀ dR] at h2
      exact_mod_cast h2
    have := denominator_inside hb hd det i1 i2
    omega
  · exact Int.floor_le_floor (mul_le_mul_of_nonneg_left lo n0.le)

/-- At tick `b + d` the count takes one of two values, and it tells the side
of the mediant on which the slope lies. -/
theorem count_at_mediant (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) {ρ : ℝ}
    (lo : (a : ℝ) / b ≤ ρ) (hi : ρ < c / d) :
    ⌊((b + d : ℤ) : ℝ) * ρ⌋ =
      if ρ < ((a + c : ℤ) : ℝ) / ((b + d : ℤ) : ℝ) then a + c - 1 else a + c := by
  have bR : (0 : ℝ) < b := by exact_mod_cast hb
  have dR : (0 : ℝ) < d := by exact_mod_cast hd
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast (show (1 : ℤ) ≤ b from hb)
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d from hd)
  have detR : (b : ℝ) * c - a * d = 1 := by exact_mod_cast det
  have sumR : (0 : ℝ) < (b : ℝ) + d := by linarith
  have lo' : (a : ℝ) ≤ ρ * b := (div_le_iff₀ bR).mp lo
  have hi' : ρ * d < c := (lt_div_iff₀ dR).mp hi
  push_cast
  split_ifs with side
  · have side' : ρ * ((b : ℝ) + d) < a + c := (lt_div_iff₀ sumR).mp side
    have below : 0 ≤ (b : ℝ) * (ρ * d - c + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right lo' dR.le]
    have := nonneg_of_mul_nonneg_right below bR
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have side' : (a : ℝ) + c ≤ ρ * ((b : ℝ) + d) := (div_le_iff₀ sumR).mp (not_lt.mp side)
    have above : 0 < (d : ℝ) * (a + 1 - ρ * b) := by
      nlinarith [mul_lt_mul_of_pos_right hi' bR]
    have := pos_of_mul_pos_right above dR.le
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

/-- The closed test of the carry-clock walk at tick `b + d`: the figure times
the tick, less the count, must lie in `[0, 1]`. A figure passes it against
every slope of the cell exactly when it is the mediant. -/
theorem mediant_passes_iff (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) (z : ℝ) :
    (∀ ρ : ℝ, (a : ℝ) / b ≤ ρ → ρ < c / d →
        0 ≤ ((b + d : ℤ) : ℝ) * z - ⌊((b + d : ℤ) : ℝ) * ρ⌋ ∧
          ((b + d : ℤ) : ℝ) * z - ⌊((b + d : ℤ) : ℝ) * ρ⌋ ≤ 1) ↔
      z = ((a + c : ℤ) : ℝ) / ((b + d : ℤ) : ℝ) := by
  have bR : (0 : ℝ) < b := by exact_mod_cast hb
  have dR : (0 : ℝ) < d := by exact_mod_cast hd
  have detR : (b : ℝ) * c - a * d = 1 := by exact_mod_cast det
  have sum : (0 : ℝ) < ((b + d : ℤ) : ℝ) := by
    push_cast
    linarith
  have ends : (a : ℝ) / b < c / d := by
    rw [div_lt_div_iff₀ bR dR]
    linarith
  have above : (a : ℝ) / b < ((a + c : ℤ) : ℝ) / ((b + d : ℤ) : ℝ) := by
    rw [div_lt_div_iff₀ bR sum]
    push_cast
    nlinarith
  have below : ((a + c : ℤ) : ℝ) / ((b + d : ℤ) : ℝ) < c / d := by
    rw [div_lt_div_iff₀ sum dR]
    push_cast
    nlinarith
  constructor
  · intro h
    have h1 := (h _ le_rfl ends).2
    have h2 := (h _ above.le below).1
    rw [count_at_mediant hb hd det le_rfl ends, if_pos above] at h1
    rw [count_at_mediant hb hd det above.le below, if_neg (lt_irrefl _)] at h2
    push_cast at h1 h2
    rw [eq_div_iff sum.ne']
    push_cast
    linarith
  · rintro rfl ρ lo hi
    rw [count_at_mediant hb hd det lo hi, mul_div_cancel₀ _ sum.ne']
    split_ifs <;> push_cast <;> constructor <;> linarith

/-- Both children at the mediant are again cells. -/
theorem children_det (det : b * c - a * d = 1) :
    b * (a + c) - a * (b + d) = 1 ∧ (b + d) * c - (a + c) * d = 1 :=
  ⟨by linear_combination det, by linear_combination det⟩

/-- The two half-widths available at the next cut. They are known before the
count that chooses between them. -/
theorem children_radius (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    ((((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ)) - a / b) / 2 = 1 / (2 * ((b : ℚ) * (b + d))) ∧
      ((c : ℚ) / d - ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ)) / 2 =
        1 / (2 * (((b : ℚ) + d) * d)) := by
  have left := (radius hb (add_pos hb hd) (children_det det).1).1
  have right := (radius (add_pos hb hd) hd (children_det det).2).1
  push_cast at left right ⊢
  exact ⟨left, right⟩

/-- The midpoint lies on the side of the mediant next to the end with the
smaller denominator, so the report tells which child would exclude it. -/
theorem midpoint_sub_mediant (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    ((a : ℚ) / b + c / d) / 2 - ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) =
      ((b : ℚ) - d) / (2 * (b * d * (b + d))) := by
  have bQ : (0 : ℚ) < b := by exact_mod_cast hb
  have dQ : (0 : ℚ) < d := by exact_mod_cast hd
  have sum : (b : ℚ) + d ≠ 0 := by positivity
  have detQ : (b : ℚ) * c - a * d = 1 := by exact_mod_cast det
  push_cast
  rw [div_add_div _ _ bQ.ne' dQ.ne', div_div, div_sub_div _ _ (by positivity) sum,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * (b : ℚ) * d * (b + d) * (b - d)) * detQ

end Cell

/-- Keep the slopes of a cell whose count at tick `n` is `count`. -/
def cut (cell : ℚ × ℚ) (n : ℕ) (count : ℤ) : ℚ × ℚ :=
  (max cell.1 ((count : ℚ) / n), min cell.2 (((count : ℚ) + 1) / n))

/-- One observed tick. The count before it is recomputed from the left end of
the cell and the public tick number, so no earlier carry is consulted. -/
def advance (cell : ℚ × ℚ) (n : ℕ) (carry : ℕ) : ℚ × ℚ :=
  cut cell (n + 1) (⌊(n : ℚ) * cell.1⌋ + carry)

/-- Take in order the carries of the ticks after `n`. -/
def follow (cell : ℚ × ℚ) (n : ℕ) : List ℕ → ℚ × ℚ
  | [] => cell
  | carry :: rest => follow (advance cell n carry) (n + 1) rest

/-- The number handed on: the midpoint as one fraction. -/
def report (cell : ℚ × ℚ) : ℚ := (cell.1 + cell.2) / 2

/-- What a report settles before the next cut arrives: the tick of that cut,
then the report for the left child and the report for the right child. -/
def nextCut (z : ℚ) : ℕ × ℚ × ℚ :=
  let cell := decodeCell z
  let left : ℚ := (cell.1.1 : ℚ) / (cell.1.2 : ℚ)
  let right : ℚ := (cell.2.1 : ℚ) / (cell.2.2 : ℚ)
  let mediant : ℚ := ((cell.1.1 + cell.2.1 : ℤ) : ℚ) / ((cell.1.2 + cell.2.2 : ℕ) : ℚ)
  (cell.1.2 + cell.2.2, report (left, mediant), report (mediant, right))

/-- Every slope of the cell has, at tick `n`, the count of the cell's left end. -/
def Settled (cell : ℚ × ℚ) (n : ℕ) : Prop :=
  ∀ ρ : ℝ, (cell.1 : ℝ) ≤ ρ → ρ < (cell.2 : ℝ) → ⌊(n : ℝ) * ρ⌋ = ⌊(n : ℚ) * cell.1⌋

/-- The carries of the slope `ρ` at the ticks after `n` are the listed ones. -/
def Yields (ρ : ℝ) : ℕ → List ℕ → Prop
  | _, [] => True
  | n, carry :: rest =>
    ⌊((n + 1 : ℕ) : ℝ) * ρ⌋ = ⌊(n : ℝ) * ρ⌋ + (carry : ℤ) ∧ Yields ρ (n + 1) rest

private theorem floor_cast_mul (n : ℕ) (q : ℚ) : ⌊(n : ℝ) * (q : ℝ)⌋ = ⌊(n : ℚ) * q⌋ := by
  rw [← Rat.floor_cast (α := ℝ) ((n : ℚ) * q)]
  push_cast
  rfl

/-- The cut keeps exactly the slopes with the stated count. -/
theorem cut_exact (cell : ℚ × ℚ) {n : ℕ} (pos : 0 < n) (count : ℤ) (ρ : ℝ) :
    ((cell.1 : ℝ) ≤ ρ ∧ ρ < cell.2 ∧ ⌊(n : ℝ) * ρ⌋ = count) ↔
      (((cut cell n count).1 : ℝ) ≤ ρ ∧ ρ < ((cut cell n count).2 : ℝ)) := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr pos
  simp only [cut, Rat.cast_max, Rat.cast_min, max_le_iff, lt_min_iff, Int.floor_eq_iff]
  push_cast
  rw [div_le_iff₀ n0, lt_div_iff₀ n0]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, by linarith, by linarith⟩

section Cell

variable {a b c d : ℤ}

/-- Below tick `b + d` the count of the left end cuts nothing away. -/
theorem cut_unchanged (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) {n : ℕ} (pos : 0 < n)
    (hn : (n : ℤ) < b + d) :
    cut ((a : ℚ) / b, (c : ℚ) / d) n ⌊(n : ℚ) * ((a : ℚ) / b)⌋ = ((a : ℚ) / b, (c : ℚ) / d) := by
  have n0 : (0 : ℚ) < n := Nat.cast_pos.mpr pos
  have bQ : (0 : ℚ) < b := by exact_mod_cast hb
  have dQ : (0 : ℚ) < d := by exact_mod_cast hd
  set k := ⌊(n : ℚ) * ((a : ℚ) / b)⌋ with hk
  have k_le : (k : ℚ) ≤ n * ((a : ℚ) / b) := Int.floor_le _
  have lt_k : (n : ℚ) * ((a : ℚ) / b) < k + 1 := Int.lt_floor_add_one _
  refine Prod.ext ?_ ?_
  · show max ((a : ℚ) / b) ((k : ℚ) / n) = a / b
    apply max_eq_left
    rw [div_le_iff₀ n0]
    linarith
  · show min ((c : ℚ) / d) (((k : ℚ) + 1) / n) = c / d
    apply min_eq_left
    by_contra h
    push Not at h
    have i1 : (n : ℤ) * a < (k + 1) * b := by
      have h1 := lt_k
      rw [← mul_div_assoc, div_lt_iff₀ bQ] at h1
      exact_mod_cast h1
    have i2 : (k + 1) * d < (n : ℤ) * c := by
      have h2 := h
      rw [div_lt_div_iff₀ n0 dQ] at h2
      have h3 : ((k : ℚ) + 1) * d < n * c := by linarith
      exact_mod_cast h3
    have := denominator_inside hb hd det i1 i2
    omega

/-- At tick `b + d` the two possible counts keep the two sides of the mediant. -/
theorem cut_children (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) {n : ℕ}
    (hn : (n : ℤ) = b + d) :
    cut ((a : ℚ) / b, (c : ℚ) / d) n (a + c - 1) = ((a : ℚ) / b, ((a + c : ℤ) : ℚ) / n) ∧
      cut ((a : ℚ) / b, (c : ℚ) / d) n (a + c) = (((a + c : ℤ) : ℚ) / n, (c : ℚ) / d) := by
  have bQ : (0 : ℚ) < b := by exact_mod_cast hb
  have dQ : (0 : ℚ) < d := by exact_mod_cast hd
  have b1 : (1 : ℚ) ≤ b := by exact_mod_cast (show (1 : ℤ) ≤ b from hb)
  have d1 : (1 : ℚ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d from hd)
  have detQ : (b : ℚ) * c - a * d = 1 := by exact_mod_cast det
  have nQ : (n : ℚ) = b + d := by exact_mod_cast hn
  have n0 : (0 : ℚ) < n := by rw [nQ]; linarith
  constructor
  · refine Prod.ext ?_ ?_
    · show max ((a : ℚ) / b) (((a + c - 1 : ℤ) : ℚ) / n) = a / b
      apply max_eq_left
      rw [div_le_div_iff₀ n0 bQ, nQ]
      push_cast
      nlinarith
    · show min ((c : ℚ) / d) ((((a + c - 1 : ℤ) : ℚ) + 1) / n) = ((a + c : ℤ) : ℚ) / n
      have e : (((a + c - 1 : ℤ) : ℚ) + 1) = ((a + c : ℤ) : ℚ) := by push_cast; ring
      rw [e]
      apply min_eq_right
      rw [div_le_div_iff₀ n0 dQ, nQ]
      push_cast
      nlinarith
  · refine Prod.ext ?_ ?_
    · show max ((a : ℚ) / b) (((a + c : ℤ) : ℚ) / n) = ((a + c : ℤ) : ℚ) / n
      apply max_eq_right
      rw [div_le_div_iff₀ bQ n0, nQ]
      push_cast
      nlinarith
    · show min ((c : ℚ) / d) ((((a + c : ℤ) : ℚ) + 1) / n) = c / d
      apply min_eq_left
      rw [div_le_div_iff₀ dQ n0, nQ]
      push_cast
      nlinarith

/-- Before tick `b + d` a carry that the left end shows returns the cell unchanged. -/
theorem advance_unchanged (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℤ) < b + d) {carry : ℕ}
    (seen : ⌊((n + 1 : ℕ) : ℚ) * ((a : ℚ) / b)⌋ = ⌊(n : ℚ) * ((a : ℚ) / b)⌋ + carry) :
    advance ((a : ℚ) / b, (c : ℚ) / d) n carry = ((a : ℚ) / b, (c : ℚ) / d) := by
  show cut _ (n + 1) (⌊(n : ℚ) * ((a : ℚ) / b)⌋ + (carry : ℤ)) = _
  rw [← seen]
  exact cut_unchanged hb hd det (Nat.succ_pos n) hn

/-- At tick `b + d`, for a cell inside `[0, 1]`: carry zero keeps the left
child and carry one keeps the right child. -/
theorem advance_children (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) (ha : 0 ≤ a)
    (hc : c ≤ d) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = b + d) :
    advance ((a : ℚ) / b, (c : ℚ) / d) n 0 =
        ((a : ℚ) / b, ((a + c : ℤ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ∧
      advance ((a : ℚ) / b, (c : ℚ) / d) n 1 =
        (((a + c : ℤ) : ℚ) / ((n + 1 : ℕ) : ℚ), (c : ℚ) / d) := by
  have bQ : (0 : ℚ) < b := by exact_mod_cast hb
  have ab : a + 1 ≤ b := by
    have h1 : a * d < b * d := by nlinarith [mul_le_mul_of_nonneg_left hc hb.le]
    have := lt_of_mul_lt_mul_right h1 hd.le
    omega
  have nZ : (n : ℤ) = b + d - 1 := by
    push_cast at hn
    linarith
  have count : ⌊(n : ℚ) * ((a : ℚ) / b)⌋ = a + c - 1 := by
    have nQ : (n : ℚ) = b + d - 1 := by exact_mod_cast nZ
    have detQ : (b : ℚ) * c - a * d = 1 := by exact_mod_cast det
    have aQ : (0 : ℚ) ≤ a := by exact_mod_cast ha
    have abQ : (a : ℚ) + 1 ≤ b := by exact_mod_cast ab
    rw [Int.floor_eq_iff, ← mul_div_assoc, le_div_iff₀ bQ, div_lt_iff₀ bQ, nQ]
    push_cast
    constructor <;> nlinarith
  obtain ⟨left, right⟩ := cut_children hb hd det hn
  refine ⟨?_, ?_⟩
  · show cut _ (n + 1) (⌊(n : ℚ) * ((a : ℚ) / b)⌋ + ((0 : ℕ) : ℤ)) = _
    rw [count, Nat.cast_zero, add_zero]
    exact left
  · show cut _ (n + 1) (⌊(n : ℚ) * ((a : ℚ) / b)⌋ + ((1 : ℕ) : ℤ)) = _
    rw [count, Nat.cast_one, sub_add_cancel]
    exact right

/-- A cell not yet cut at tick `n` is settled there. -/
theorem settled_cell (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) {n : ℕ}
    (hn : (n : ℤ) < b + d) : Settled ((a : ℚ) / b, (c : ℚ) / d) n := by
  intro ρ lo hi
  have lo' : (a : ℝ) / b ≤ ρ := by simpa using lo
  have hi' : ρ < (c : ℝ) / d := by simpa using hi
  show ⌊(n : ℝ) * ρ⌋ = ⌊(n : ℚ) * ((a : ℚ) / b)⌋
  rw [count_determined hb hd det lo' hi' hn, ← floor_cast_mul]
  push_cast
  rfl

/-- Read from the midpoint alone: the tick `b + d` of the next cut and the
midpoints of the two children. -/
theorem nextCut_midpoint (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) :
    ((nextCut (((a : ℚ) / b + c / d) / 2)).1 : ℤ) = b + d ∧
      (nextCut (((a : ℚ) / b + c / d) / 2)).2.1 =
        report ((a : ℚ) / b, ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ)) ∧
      (nextCut (((a : ℚ) / b + c / d) / 2)).2.2 =
        report (((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ), (c : ℚ) / d) := by
  obtain ⟨n1, d1, n2, d2⟩ := decodeCell_ends hb hd det
  have e1 : (((decodeCell (((a : ℚ) / b + c / d) / 2)).1.2 : ℕ) : ℚ) = b := by exact_mod_cast d1
  have e2 : (((decodeCell (((a : ℚ) / b + c / d) / 2)).2.2 : ℕ) : ℚ) = d := by exact_mod_cast d2
  refine ⟨?_, ?_, ?_⟩
  · simp only [nextCut]
    push_cast
    rw [d1, d2]
  · simp only [nextCut, report]
    push_cast
    rw [n1, n2, e1, e2]
  · simp only [nextCut, report]
    push_cast
    rw [n1, n2, e1, e2]

/-- A cell is the image of the tails in `[0, 1]` under the prefix whose two
end values are its ends. The tail one half is sent to the mediant, and the
tail `b / (b + d)` to the midpoint. -/
theorem cell_prefix (hb : 0 < b) (hd : 0 < d) :
    prefixValue a (c - a) b (d - b) 0 = (a : ℝ) / b ∧
      prefixValue a (c - a) b (d - b) 1 = (c : ℝ) / d ∧
      prefixValue a (c - a) b (d - b) (1 / 2) = ((a : ℝ) + c) / ((b : ℝ) + d) ∧
      prefixValue a (c - a) b (d - b) ((b : ℝ) / ((b : ℝ) + d)) = ((a : ℝ) / b + c / d) / 2 := by
  have bR : (0 : ℝ) < b := by exact_mod_cast hb
  have dR : (0 : ℝ) < d := by exact_mod_cast hd
  have zero : prefixValue (a : ℝ) (c - a) b (d - b) 0 = (a : ℝ) / b := by simp [prefixValue]
  have one : prefixValue (a : ℝ) (c - a) b (d - b) 1 = (c : ℝ) / d := by simp [prefixValue]
  refine ⟨zero, one, ?_, ?_⟩
  · rw [value_at_half]
    congr 1 <;> ring
  · have h := value_at_representative (p := (a : ℝ)) (p' := (c : ℝ) - a) (q := (b : ℝ))
      (q' := (d : ℝ) - b) bR (by linarith)
    rw [show 2 * (b : ℝ) + ((d : ℝ) - b) = b + d by ring, zero, one] at h
    exact h

end Cell

/-- The best report after an integer prefix is the midpoint of a cell, so it
returns the two end values of the prefix. Their order follows the sign of the
determinant. -/
theorem decode_prefix {p p' q q' : ℤ} (hq : 0 < q) (hq' : 0 < q + q') :
    (p' * q - p * q' = 1 →
        decode (((p : ℚ) / q + ((p + p' : ℤ) : ℚ) / ((q + q' : ℤ) : ℚ)) / 2) =
          ((p : ℚ) / q, ((p + p' : ℤ) : ℚ) / ((q + q' : ℤ) : ℚ))) ∧
      (p * q' - p' * q = 1 →
        decode (((p : ℚ) / q + ((p + p' : ℤ) : ℚ) / ((q + q' : ℤ) : ℚ)) / 2) =
          (((p + p' : ℤ) : ℚ) / ((q + q' : ℤ) : ℚ), (p : ℚ) / q)) := by
  constructor
  · intro det
    exact decode_midpoint hq hq' (by linear_combination det)
  · intro det
    rw [add_comm ((p : ℚ) / q)]
    exact decode_midpoint hq' hq (by linear_combination det)

/-- At tick zero every slope has count zero. -/
theorem settled_root : Settled (0, 1) 0 := by
  intro ρ _ _
  simp

/-- From a settled cell, one update keeps exactly the slopes whose carry at
tick `n + 1` is the one received. -/
theorem advance_exact {cell : ℚ × ℚ} {n : ℕ} (settled : Settled cell n) (carry : ℕ) (ρ : ℝ) :
    ((cell.1 : ℝ) ≤ ρ ∧ ρ < (cell.2 : ℝ) ∧
        ⌊((n + 1 : ℕ) : ℝ) * ρ⌋ = ⌊(n : ℝ) * ρ⌋ + (carry : ℤ)) ↔
      (((advance cell n carry).1 : ℝ) ≤ ρ ∧ ρ < ((advance cell n carry).2 : ℝ)) := by
  unfold advance
  rw [← cut_exact cell (Nat.succ_pos n)]
  constructor
  · rintro ⟨lo, hi, h⟩
    exact ⟨lo, hi, by rw [h, settled ρ lo hi]⟩
  · rintro ⟨lo, hi, h⟩
    exact ⟨lo, hi, by rw [h, settled ρ lo hi]⟩

/-- The updated cell is settled at the next tick. -/
theorem advance_settled {cell : ℚ × ℚ} {n : ℕ} (settled : Settled cell n) (carry : ℕ) :
    Settled (advance cell n carry) (n + 1) := by
  intro ρ lo hi
  obtain ⟨lo₁, hi₁, h₁⟩ := (advance_exact settled carry ρ).mpr ⟨lo, hi⟩
  obtain ⟨lo₀, hi₀, h₀⟩ := (advance_exact settled carry ((advance cell n carry).1 : ℝ)).mpr
    ⟨le_rfl, lt_of_le_of_lt lo hi⟩
  rw [h₁, settled ρ lo₁ hi₁, ← settled _ lo₀ hi₀, ← h₀, floor_cast_mul]

/-- From a settled cell and any carries, the receiver keeps exactly the
slopes of the cell that yield those carries. -/
theorem follow_exact : ∀ (carries : List ℕ) {cell : ℚ × ℚ} {n : ℕ}, Settled cell n → ∀ ρ : ℝ,
    ((cell.1 : ℝ) ≤ ρ ∧ ρ < (cell.2 : ℝ) ∧ Yields ρ n carries) ↔
      (((follow cell n carries).1 : ℝ) ≤ ρ ∧ ρ < ((follow cell n carries).2 : ℝ))
  | [], cell, n, _, ρ => by simp [Yields, follow]
  | carry :: rest, cell, n, settled, ρ => by
    have step := advance_exact settled carry ρ
    have later := follow_exact rest (advance_settled settled carry) ρ
    simp only [follow, Yields]
    rw [← later]
    constructor
    · rintro ⟨lo, hi, h, more⟩
      obtain ⟨lo', hi'⟩ := step.mp ⟨lo, hi, h⟩
      exact ⟨lo', hi', more⟩
    · rintro ⟨lo', hi', more⟩
      obtain ⟨lo, hi, h⟩ := step.mpr ⟨lo', hi'⟩
      exact ⟨lo, hi, h, more⟩

/-- Continuation from the report. A receiver given the midpoint of a cell and
a tick number below `b + d` keeps, after any later carries, exactly the
slopes of that cell which yield them. -/
theorem follow_report {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (det : b * c - a * d = 1) {n : ℕ}
    (hn : (n : ℤ) < b + d) (carries : List ℕ) (ρ : ℝ) :
    ((a : ℝ) / b ≤ ρ ∧ ρ < (c : ℝ) / d ∧ Yields ρ n carries) ↔
      (((follow (decode (((a : ℚ) / b + c / d) / 2)) n carries).1 : ℝ) ≤ ρ ∧
        ρ < ((follow (decode (((a : ℚ) / b + c / d) / 2)) n carries).2 : ℝ)) := by
  rw [decode_midpoint hb hd det, ← follow_exact carries (settled_cell hb hd det hn) ρ]
  push_cast
  rfl

/-! The walk by three halves. The producer knows the multiplier. The receiver
of the carries is given their number and never the multiplier. A verifier
compares each halving count with an exact power. -/
section Trace

open CarryClock

local notation "L" => Real.logb 2

private theorem at_tick {f : ℕ → ℕ} {l : List ℕ} {N : ℕ} (h : (List.range N).map f = l) {n : ℕ}
    (hn : n < N) : f n = l.getD n 0 := by
  subst h
  simp [hn]

private theorem carries_of_counts (m : ℝ) (N : ℕ) :
    (List.range N).map (fun k => carry m (orbit m k)) =
      (List.range N).map fun k =>
        ((List.range (N + 1)).map (turns m)).getD (k + 1) 0 -
          ((List.range (N + 1)).map (turns m)).getD k 0 := by
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  rw [← at_tick rfl (show k + 1 < N + 1 by omega), ← at_tick rfl (show k < N + 1 by omega),
    turns_succ]
  omega

/-- On every walk the logarithm of the multiplier yields the carries. -/
theorem walk_yields {m : ℝ} (hm : m ∈ Set.Ico 1 2) (n k : ℕ) :
    Yields (L m) n ((List.range' n k).map fun i => carry m (orbit m i)) := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih =>
    rw [List.range'_succ, List.map_cons]
    refine ⟨?_, ih (n + 1)⟩
    rw [turns_floor hm, turns_floor hm, turns_succ, Nat.cast_add]

private theorem range_eighteen :
    List.range 18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] := by decide

private theorem range_eleven : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide

/-- Halving counts of the walk by three halves at ticks 0 through 17. -/
theorem counts_three_halves :
    (List.range 18).map (turns (3/2)) =
      [0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9] := by
  have hm : (3/2 : ℝ) ∈ Set.Ico 1 2 := by norm_num
  rw [range_eighteen]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  and_intros <;> exact turns_eq hm (by norm_num) (by norm_num)

/-- The walk by 151/100 has the same counts through tick 16 and one more at tick 17. -/
theorem counts_151_hundredths :
    (List.range 18).map (turns (151/100)) =
      [0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10] := by
  have hm : (151/100 : ℝ) ∈ Set.Ico 1 2 := by norm_num
  rw [range_eighteen]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  and_intros <;> exact turns_eq hm (by norm_num) (by norm_num)

/-- The carries at ticks 1 through 17 that the receiver of the walk by three halves is given. -/
theorem carries_three_halves :
    (List.range 17).map (fun k => carry (3/2) (orbit (3/2) k)) =
      [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] := by
  rw [carries_of_counts, counts_three_halves]
  decide

theorem carries_151_hundredths :
    (List.range 17).map (fun k => carry (151/100) (orbit (151/100) k)) =
      [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1] := by
  rw [carries_of_counts, counts_151_hundredths]
  decide

private theorem twelve_cell {ρ : ℝ} (lo : 7/12 ≤ ρ) (hi : ρ < 3/5) {n : ℕ} (hn : n < 17) :
    ⌊(n : ℝ) * ρ⌋ = ⌊(n : ℝ) * (7/12)⌋ := by
  have h := count_determined (a := 7) (b := 12) (c := 3) (d := 5) (by norm_num) (by norm_num)
    (by norm_num) (ρ := ρ) (by simpa using lo) (by simpa using hi) (n := n) (by omega)
  simpa using h

private theorem seventeen_count {ρ : ℝ} (lo : 7/12 ≤ ρ) (hi : ρ < 3/5) :
    ⌊(17 : ℝ) * ρ⌋ = if ρ < 10/17 then 9 else 10 := by
  have h := count_at_mediant (a := 7) (b := 12) (c := 3) (d := 5) (by norm_num) (by norm_num)
    (by norm_num) (ρ := ρ) (by simpa using lo) (by simpa using hi)
  norm_num at h
  exact h

/-- The counts at ticks 5 and 12 place the logarithm of the multiplier in the cell. -/
private theorem slope_mem {m : ℝ} (hm : m ∈ Set.Ico 1 2) (c5 : turns m 5 = 2)
    (c12 : turns m 12 = 7) : 7/12 ≤ L m ∧ L m < 3/5 := by
  have a := Int.floor_eq_iff.mp (turns_floor hm 5)
  have b := Int.floor_eq_iff.mp (turns_floor hm 12)
  rw [c5] at a
  rw [c12] at b
  norm_num at a b
  constructor <;> linarith [a.2, b.1]

private theorem twelve_iff {m : ℝ} (hm : m ∈ Set.Ico 1 2) (c5 : turns m 5 = 2)
    (c12 : turns m 12 = 7) (ρ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 12 → ⌊(n : ℝ) * ρ⌋ = turns m n) ↔ 7/12 ≤ ρ ∧ ρ < 3/5 := by
  constructor
  · intro h
    have a := Int.floor_eq_iff.mp (h 5 (by norm_num) (by norm_num))
    have b := Int.floor_eq_iff.mp (h 12 (by norm_num) (by norm_num))
    rw [c5] at a
    rw [c12] at b
    norm_num at a b
    constructor <;> linarith [a.2, b.1]
  · rintro ⟨lo, hi⟩ n - h12
    obtain ⟨llo, lhi⟩ := slope_mem hm c5 c12
    rw [twelve_cell lo hi (by omega), ← twelve_cell llo lhi (by omega), turns_floor hm]

private theorem seventeen_iff {m : ℝ} (hm : m ∈ Set.Ico 1 2) (c5 : turns m 5 = 2)
    (c12 : turns m 12 = 7) (ρ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 17 → ⌊(n : ℝ) * ρ⌋ = turns m n) ↔
      7/12 ≤ ρ ∧ ρ < 3/5 ∧ (if ρ < 10/17 then (9 : ℤ) else 10) = turns m 17 := by
  obtain ⟨llo, lhi⟩ := slope_mem hm c5 c12
  constructor
  · intro h
    obtain ⟨lo, hi⟩ := (twelve_iff hm c5 c12 ρ).mp fun n h1 h12 => h n h1 (by omega)
    have h17 := h 17 (by norm_num) (by norm_num)
    push_cast at h17
    rw [seventeen_count lo hi] at h17
    exact ⟨lo, hi, h17⟩
  · rintro ⟨lo, hi, h17⟩ n - le
    rcases Nat.lt_or_ge n 17 with small | big
    · rw [twelve_cell lo hi small, ← twelve_cell llo lhi small, turns_floor hm]
    · obtain rfl : n = 17 := by omega
      push_cast
      rw [seventeen_count lo hi, h17]

private theorem c5 : turns (3/2) 5 = 2 := at_tick counts_three_halves (show 5 < 18 by norm_num)
private theorem c12 : turns (3/2) 12 = 7 := at_tick counts_three_halves (show 12 < 18 by norm_num)
private theorem c17 : turns (3/2) 17 = 9 := at_tick counts_three_halves (show 17 < 18 by norm_num)
private theorem o5 : turns (151/100) 5 = 2 :=
  at_tick counts_151_hundredths (show 5 < 18 by norm_num)
private theorem o12 : turns (151/100) 12 = 7 :=
  at_tick counts_151_hundredths (show 12 < 18 by norm_num)
private theorem o17 : turns (151/100) 17 = 10 :=
  at_tick counts_151_hundredths (show 17 < 18 by norm_num)

/-- The slopes whose floor counts are the twelve observed counts. The set is
closed at seven twelfths and open at three fifths. -/
theorem feasible_twelve (ρ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 12 → ⌊(n : ℝ) * ρ⌋ = turns (3/2) n) ↔ 7/12 ≤ ρ ∧ ρ < 3/5 :=
  twelve_iff (by norm_num) c5 c12 ρ

/-- The worst error of a report over those slopes. The least is `1/120`, and
only `71/120` attains it. -/
theorem report_twelve (z τ : ℝ) :
    (∀ ρ : ℝ, (∀ n : ℕ, 1 ≤ n → n ≤ 12 → ⌊(n : ℝ) * ρ⌋ = turns (3/2) n) → |z - ρ| ≤ τ) ↔
      |z - 71/120| + 1/120 ≤ τ := by
  rw [show (71/120 : ℝ) = (7/12 + 3/5) / 2 by norm_num,
    show (1/120 : ℝ) = (3/5 - 7/12) / 2 by norm_num, ← Ico_within_iff (by norm_num)]
  constructor
  · intro h ρ hρ
    exact h ρ ((feasible_twelve ρ).mpr hρ)
  · intro h ρ hρ
    exact h ρ ((feasible_twelve ρ).mp hρ)

private theorem rational_between {lo hi : ℝ} (h : lo < hi) (pos : 0 < lo) (one : hi < 1) :
    ∃ m : ℚ, (m : ℝ) ∈ Set.Ico 1 2 ∧ lo < L (m : ℝ) ∧ L (m : ℝ) < hi := by
  obtain ⟨m, hm1, hm2⟩ :=
    exists_rat_btwn (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h)
  have m1 : (1 : ℝ) < m := lt_trans (Real.one_lt_rpow (by norm_num) pos) hm1
  have m2 : (m : ℝ) < 2 := by
    have top : (2 : ℝ) ^ hi < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) one
    rw [Real.rpow_one] at top
    linarith
  have mpos : (0 : ℝ) < m := by linarith
  exact ⟨m, ⟨m1.le, m2⟩, (Real.lt_logb_iff_rpow_lt (by norm_num) mpos).mpr hm1,
    (Real.logb_lt_iff_lt_rpow (by norm_num) mpos).mpr hm2⟩

/-- The same answer when the multiplier is known to be a fraction. The slopes
of such multipliers fill no interval, and the scalar statement needs only
their two extremes. -/
theorem report_twelve_rational (z τ : ℝ) :
    (∀ m : ℚ, (m : ℝ) ∈ Set.Ico 1 2 →
        (∀ n : ℕ, 1 ≤ n → n ≤ 12 → turns (m : ℝ) n = turns (3/2) n) → |z - L (m : ℝ)| ≤ τ) ↔
      |z - 71/120| + 1/120 ≤ τ := by
  let S : Set ℝ := {x | ∃ m : ℚ, (m : ℝ) ∈ Set.Ico 1 2 ∧ 7/12 ≤ L (m : ℝ) ∧
    L (m : ℝ) < 3/5 ∧ L (m : ℝ) = x}
  have same : ∀ m : ℚ, (m : ℝ) ∈ Set.Ico 1 2 →
      ((∀ n : ℕ, 1 ≤ n → n ≤ 12 → turns (m : ℝ) n = turns (3/2) n) ↔
        7/12 ≤ L (m : ℝ) ∧ L (m : ℝ) < 3/5) := by
    intro m hm
    rw [← feasible_twelve]
    constructor
    · intro h n h1 h12
      rw [turns_floor hm, h n h1 h12]
    · intro h n h1 h12
      have count := h n h1 h12
      rw [turns_floor hm] at count
      exact_mod_cast count
  have lo : IsGLB S (7/12) := by
    refine ⟨?_, ?_⟩
    · rintro x ⟨m, -, h, -, rfl⟩
      exact h
    · intro y hy
      by_contra above
      push Not at above
      obtain ⟨m, hm, l1, l2⟩ := rational_between (lo := 7/12) (hi := min y (3/5))
        (lt_min above (by norm_num)) (by norm_num)
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      have mem : L (m : ℝ) ∈ S :=
        ⟨m, hm, l1.le, lt_of_lt_of_le l2 (min_le_right _ _), rfl⟩
      linarith [hy mem, min_le_left y (3/5 : ℝ)]
  have hi : IsLUB S (3/5) := by
    refine ⟨?_, ?_⟩
    · rintro x ⟨m, -, -, h, rfl⟩
      exact h.le
    · intro y hy
      by_contra below
      push Not at below
      obtain ⟨m, hm, l1, l2⟩ := rational_between (lo := max y (7/12)) (hi := 3/5)
        (max_lt below (by norm_num)) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
        (by norm_num)
      have mem : L (m : ℝ) ∈ S := ⟨m, hm, (le_max_right _ _).trans l1.le, l2, rfl⟩
      linarith [hy mem, le_max_left y (7/12 : ℝ)]
  rw [show (71/120 : ℝ) = (7/12 + 3/5) / 2 by norm_num,
    show (1/120 : ℝ) = (3/5 - 7/12) / 2 by norm_num, ← within_iff lo hi]
  constructor
  · rintro h x ⟨m, hm, l1, l2, rfl⟩
    exact h m hm ((same m hm).mpr ⟨l1, l2⟩)
  · intro h m hm counts
    obtain ⟨l1, l2⟩ := (same m hm).mp counts
    exact h _ ⟨m, hm, l1, l2, rfl⟩

/-- Through tick 17 the walk by three halves keeps the slopes left of the mediant `10/17`. -/
theorem feasible_seventeen (ρ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 17 → ⌊(n : ℝ) * ρ⌋ = turns (3/2) n) ↔ 7/12 ≤ ρ ∧ ρ < 10/17 := by
  rw [seventeen_iff (by norm_num) c5 c12, c17]
  constructor
  · rintro ⟨lo, -, h⟩
    refine ⟨lo, ?_⟩
    by_contra side
    rw [if_neg side] at h
    norm_num at h
  · rintro ⟨lo, hi⟩
    exact ⟨lo, by linarith, by rw [if_pos hi]; rfl⟩

/-- Through tick 17 the walk by 151/100 keeps the slopes right of the mediant. -/
theorem feasible_seventeen_151 (ρ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 17 → ⌊(n : ℝ) * ρ⌋ = turns (151/100) n) ↔
      10/17 ≤ ρ ∧ ρ < 3/5 := by
  rw [seventeen_iff (by norm_num) o5 o12, o17]
  constructor
  · rintro ⟨-, hi, h⟩
    refine ⟨?_, hi⟩
    by_contra side
    rw [if_pos (not_le.mp side)] at h
    norm_num at h
  · rintro ⟨lo, hi⟩
    exact ⟨by linarith, hi, by rw [if_neg (not_lt.mpr lo)]; rfl⟩

/-- The worst error over the slopes kept at tick 17, on each walk. The two
half-widths `1/408` and `1/170` were known at tick 12. -/
theorem report_seventeen (z τ : ℝ) :
    ((∀ ρ : ℝ, (∀ n : ℕ, 1 ≤ n → n ≤ 17 → ⌊(n : ℝ) * ρ⌋ = turns (3/2) n) → |z - ρ| ≤ τ) ↔
        |z - 239/408| + 1/408 ≤ τ) ∧
      ((∀ ρ : ℝ, (∀ n : ℕ, 1 ≤ n → n ≤ 17 → ⌊(n : ℝ) * ρ⌋ = turns (151/100) n) →
        |z - ρ| ≤ τ) ↔ |z - 101/170| + 1/170 ≤ τ) := by
  constructor
  · rw [show (239/408 : ℝ) = (7/12 + 10/17) / 2 by norm_num,
      show (1/408 : ℝ) = (10/17 - 7/12) / 2 by norm_num, ← Ico_within_iff (by norm_num)]
    constructor
    · intro h ρ hρ
      exact h ρ ((feasible_seventeen ρ).mpr hρ)
    · intro h ρ hρ
      exact h ρ ((feasible_seventeen ρ).mp hρ)
  · rw [show (101/170 : ℝ) = (10/17 + 3/5) / 2 by norm_num,
      show (1/170 : ℝ) = (3/5 - 10/17) / 2 by norm_num, ← Ico_within_iff (by norm_num)]
    constructor
    · intro h ρ hρ
      exact h ρ ((feasible_seventeen_151 ρ).mpr hρ)
    · intro h ρ hρ
      exact h ρ ((feasible_seventeen_151 ρ).mp hρ)

/-- The two receivers on the carries of the walk. One is given the twelve
carries. The other is given the fraction `71/120` and the tick number
12, then the later carries. Its cell at tick 17 is the one the whole record
gives, on the walk by three halves and on the walk by 151/100. On the walk by
three halves the cut at tick 17 leaves the fraction `71/120` outside. -/
theorem handoff :
    let carries := (List.range 17).map fun k => carry (3/2) (orbit (3/2) k)
    let other := (List.range 17).map fun k => carry (151/100) (orbit (151/100) k)
    let held := follow (0, 1) 0 (carries.take 12)
    let received := report held
    held = (7/12, 3/5) ∧ received = 71/120 ∧
      decode received = held ∧ decodeCell received = ((7, 12), (3, 5)) ∧
      other.take 16 = carries.take 16 ∧
      follow (decode received) 12 ((carries.take 16).drop 12) = held ∧
      follow (decode received) 12 (carries.drop 12) = (7/12, 10/17) ∧
      follow (decode received) 12 (other.drop 12) = (10/17, 3/5) ∧
      follow (decode received) 12 (carries.drop 12) = follow (0, 1) 0 carries ∧
      follow (decode received) 12 (other.drop 12) = follow (0, 1) 0 other ∧
      nextCut received = (17, 239/408, 101/170) ∧
      report (follow (decode received) 12 (carries.drop 12)) = (nextCut received).2.1 ∧
      report (follow (decode received) 12 (other.drop 12)) = (nextCut received).2.2 ∧
      (follow (decode received) 12 (carries.drop 12)).2 ≤ received ∧
      (follow (decode received) 12 (other.drop 12)).1 ≤ received := by
  simp only [carries_three_halves, carries_151_hundredths]
  decide +kernel

/-- The fraction handed on does not tell the tick. On the walk by 151/100 it
is `71/120` at each of ticks 12 through 16. A receiver told tick 16 in place
of tick 12 takes the carry of tick 13 for the carry of tick 17 and keeps the
side of the mediant that the walk leaves. -/
theorem report_omits_tick :
    let other := (List.range 17).map fun k => carry (151/100) (orbit (151/100) k)
    (∀ n ∈ [12, 13, 14, 15, 16], report (follow (0, 1) 0 (other.take n)) = 71/120) ∧
      follow (decode (71/120)) 16 ((other.drop 12).take 1) = (7/12, 10/17) ∧
      follow (decode (71/120)) 12 (other.drop 12) = (10/17, 3/5) := by
  simp only [carries_151_hundredths]
  decide +kernel

/-- Halving counts of the walks by eight fifths and by seven quarters through tick 10. -/
theorem counts_control :
    (List.range 11).map (turns (8/5)) = [0, 0, 1, 2, 2, 3, 4, 4, 5, 6, 6] ∧
      (List.range 11).map (turns (7/4)) = [0, 0, 1, 2, 3, 4, 4, 5, 6, 7, 8] := by
  have h1 : (8/5 : ℝ) ∈ Set.Ico 1 2 := by norm_num
  have h2 : (7/4 : ℝ) ∈ Set.Ico 1 2 := by norm_num
  rw [range_eleven]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩
  · and_intros <;> exact turns_eq h1 (by norm_num) (by norm_num)
  · and_intros <;> exact turns_eq h2 (by norm_num) (by norm_num)

/-- Three things one could hand on at tick 10, tried on the cells of two
walks. The half-widths agree and the binary digits of the midpoints just after the point
agree, while the next cuts come at ticks 13 and 11. The exact midpoints
differ and each decodes to its own cell. -/
theorem coarser_handoffs :
    let fifths := follow (0, 1) 0 ((List.range 10).map fun k => carry (8/5) (orbit (8/5) k))
    let quarters := follow (0, 1) 0 ((List.range 10).map fun k => carry (7/4) (orbit (7/4) k))
    fifths = (2/3, 7/10) ∧ quarters = (4/5, 5/6) ∧
      (fifths.2 - fifths.1) / 2 = 1/60 ∧ (quarters.2 - quarters.1) / 2 = 1/60 ∧
      ⌊2 * report fifths⌋ = 1 ∧ ⌊2 * report quarters⌋ = 1 ∧
      fifths.1.den + fifths.2.den = 13 ∧ quarters.1.den + quarters.2.den = 11 ∧
      report fifths = 41/60 ∧ report quarters = 49/60 ∧
      decode (41/60) = fifths ∧ decode (49/60) = quarters := by
  have c1 : (List.range 10).map (fun k => carry (8/5) (orbit (8/5) k)) =
      [0, 1, 1, 0, 1, 1, 0, 1, 1, 0] := by
    rw [carries_of_counts, counts_control.1]
    decide
  have c2 : (List.range 10).map (fun k => carry (7/4) (orbit (7/4) k)) =
      [0, 1, 1, 1, 1, 0, 1, 1, 1, 1] := by
    rw [carries_of_counts, counts_control.2]
    decide
  simp only [c1, c2]
  decide +kernel

end Trace

end Landfall.CellMidpoint
