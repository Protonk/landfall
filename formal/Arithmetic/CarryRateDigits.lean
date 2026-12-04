import Arithmetic.CarryCells

/-! Ordinary continued fractions of an irrational carry rate. A stage holds the two
consecutive convergents as one existing Stern–Brocot cell. Its complete quotient is
a specification parameter. The carry receiver never stores this real number. -/

namespace Landfall.CarryRateDigits

open SternBrocot CarryCells

/-- Repeat a direction. The fixed endpoint is the right endpoint when the bit is true. -/
theorem run_cell (w : List Bool) (side : Bool) (k : ℕ) :
    let I := cell w
    cell (w ++ List.replicate k side) =
      if side then ⟨I.a + k * I.c, I.b + k * I.d, I.c, I.d⟩
      else ⟨I.a, I.b, I.c + k * I.a, I.d + k * I.b⟩ := by
  induction k with
  | zero => cases side <;> simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, cell_snoc, ih]
    cases side <;> simp [Cell.child, Nat.succ_mul, Nat.add_comm, Nat.add_left_comm]

/-- A complete digit list with its physical horizon recovers the remaining repeated letters.
Here v is the moving denominator at the first letter of the open run, s the fixed one. -/
theorem open_run_length {N v s k : ℕ} (hv : 0 < v) (hs : 0 < s)
    (reached : v + k * s ≤ max 1 N) (before : N < v + (k + 1) * s) :
    (N - v) / s = k := by
  apply Nat.div_eq_of_lt_le
  · cases N <;> simp at reached ⊢
    · by_contra! pos
      have : 0 < k * s := Nat.mul_pos (Nat.pos_of_ne_zero pos.1) hs
      omega
    · omega
  · have pos : 0 < (k + 1) * s := Nat.mul_pos (by omega) hs
    omega

/-- (old + u · new) in numerator and denominator, with the new convergent on side s. -/
noncomputable def withTail (I : Cell) (s : Bool) (u : ℝ) : ℝ :=
  if s then (I.a + u * I.c) / (I.b + u * I.d) else (I.c + u * I.a) / (I.d + u * I.b)

private theorem tail_position {I : Cell} (h : I.Unimodular) {u : ℝ} (hu : 1 < u) (s : Bool) :
    withTail I s u ∈ Set.Ioo I.left I.right ∧
      (if s then I.mediant < withTail I s u else withTail I s u < I.mediant) := by
  have B : (0 : ℝ) < I.b := Nat.cast_pos.mpr h.2.1
  have D : (0 : ℝ) < I.d := Nat.cast_pos.mpr h.2.2
  have det : (I.b : ℝ) * I.c = I.a * I.d + 1 := by exact_mod_cast h.1
  have pos : 0 < u := by linarith
  have udet := congrArg (u * ·) det
  cases s <;> simp only [withTail, Bool.false_eq_true, if_false, if_true, Cell.left, Cell.right,
    Cell.mediant, Set.mem_Ioo] <;>
    constructor <;> first | constructor | skip
  all_goals rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  all_goals nlinarith

/-- Complete quotient of the ordinary CF after removing the current digit. -/
noncomputable def nextTail (u : ℝ) : ℝ := (u - ⌊u⌋₊)⁻¹

private theorem tail_remainder {u : ℝ} (h : 1 < u) (irr : Irrational u) :
    0 < u - ⌊u⌋₊ ∧ u - ⌊u⌋₊ < 1 := by
  have ne := (irr.sub_natCast ⌊u⌋₊).ne_rational 0 1
  norm_num at ne
  exact ⟨lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le (by linarith))) (Ne.symm ne),
    by linarith [Nat.lt_floor_add_one u]⟩

/-- At stage i ≥ 1 the cell endpoints are r_(i-1), r_i, and tail is the
complete quotient whose integer part is digit a_(i+1). -/
structure Stage where
  word : List Bool
  keepRight : Bool
  tail : ℝ

def Stage.Valid (S : Stage) (θ : ℝ) : Prop :=
  1 < S.tail ∧ Irrational S.tail ∧ θ = withTail (cell S.word) S.keepRight S.tail

noncomputable def first (θ : ℝ) : Stage :=
  ⟨List.replicate (⌊θ⁻¹⌋₊ - 1) false, true, nextTail θ⁻¹⟩

noncomputable def Stage.next (S : Stage) : Stage :=
  ⟨S.word ++ List.replicate ⌊S.tail⌋₊ S.keepRight, !S.keepRight, nextTail S.tail⟩

theorem first_valid {θ : ℝ} (unit : θ ∈ Set.Ioo 0 1) (irr : Irrational θ) : (first θ).Valid θ := by
  have h : 1 < θ⁻¹ := one_lt_inv_iff₀.mpr unit
  have r := tail_remainder h irr.inv
  have n := (Nat.one_le_floor_iff θ⁻¹).mpr h.le
  refine ⟨one_lt_inv_iff₀.mpr r, (irr.inv.sub_natCast _).inv, ?_⟩
  simp only [first, one_sided, Nat.sub_add_cancel n, withTail, if_true, Nat.cast_zero,
    Nat.cast_one, mul_one, zero_add, nextTail]
  generalize hz : θ⁻¹ - (⌊θ⁻¹⌋₊ : ℝ) = z at r ⊢
  have zpos : 0 < z⁻¹ := inv_pos.mpr r.1
  have den : 0 < 1 + z⁻¹ * (⌊θ⁻¹⌋₊ : ℝ) := by positivity
  apply (eq_div_iff den.ne').mpr
  apply (mul_right_cancel₀ r.1.ne')
  have cancel := inv_mul_cancel₀ r.1.ne'
  have id := mul_inv_cancel₀ unit.1.ne'
  linear_combination -θ * hz + (θ * (⌊θ⁻¹⌋₊ : ℝ) - 1) * cancel + id

private theorem swap_tail (a b c d u k : ℝ) (ne : u - k ≠ 0) :
    (a + u*c) / (b + u*d) = (c + (u-k)⁻¹*(a+k*c)) / (d + (u-k)⁻¹*(b+k*d)) := by
  conv_rhs => rw [← mul_div_mul_left _ _ ne]
  congr 1 <;> rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ne, one_mul] <;> ring

theorem Stage.Valid.next {S : Stage} {θ : ℝ} (ok : S.Valid θ) : S.next.Valid θ := by
  obtain ⟨h, irr, eq⟩ := ok
  have r := tail_remainder h irr
  refine ⟨one_lt_inv_iff₀.mpr r, (irr.sub_natCast _).inv, ?_⟩
  rw [eq]
  simp only [Stage.next, run_cell]
  cases s : S.keepRight <;> simp [withTail, nextTail]
  all_goals exact swap_tail _ _ _ _ _ _ r.1.ne'

noncomputable def stage (θ : ℝ) : ℕ → Stage
  | 0 => first θ
  | i + 1 => (stage θ i).next

theorem stage_valid {θ : ℝ} (unit : θ ∈ Set.Ioo 0 1) (irr : Irrational θ) (i : ℕ) :
    (stage θ i).Valid θ := by
  induction i with
  | zero => exact first_valid unit irr
  | succ i ih => exact ih.next

/-- The first letter in the opposite run closes the pending digit at the sum of
the two convergent denominators. Every earlier bit in the stream is already accounted for. -/
theorem digit_closure {θ : ℝ} {S : Stage} (ok : S.Valid θ) {bit : ℕ → Bool} (bits : Produces θ bit) :
    let I := cell S.word
    let q := I.b + I.d
    read bit (q - 1) = S.word ∧ read bit q = S.word ++ [S.keepRight] := by
  have pos := tail_position (unimodular S.word) ok.1 S.keepRight
  rw [← ok.2.2] at pos
  let I := cell S.word
  let q := I.b + I.d
  have h := SternBrocot.pos S.word
  have hq : 1 < q := by dsimp [q, I]; omega
  have inside : θ ∈ Set.Ico I.left I.right := ⟨pos.1.1.le, pos.1.2⟩
  have before : read bit (q-1) = S.word := read_of_cell bits _ inside (by dsimp [q, I]; omega)
    (by change q - 1 < q; omega)
  have inc := threshold_direction bits inside (show q - 1 + 1 = I.b + I.d from Nat.sub_add_cancel (by omega))
  have direction : bit (q-1) = S.keepRight := by
    cases side : S.keepRight
    · have lt : θ < I.mediant := by simpa [side] using pos.2
      cases v : bit (q-1)
      · rfl
      · exact (lt.not_ge (inc.mp v)).elim
    · exact inc.mpr (le_of_lt (by simpa [side] using pos.2))
  refine ⟨before, ?_⟩
  change read bit q = _
  conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), CarryCells.read.eq_2, before]
  rw [update, if_pos (Nat.sub_add_cancel (by omega : 1 ≤ q)), direction]

/-- At stage (r_i,r_(i+1)) the older convergent r_i first fails the closed range
test at q_i + q_(i+1). Stage zero uses r_0 = 0/1, r_1 = 1/a_1. -/
theorem convergent_exposure {θ : ℝ} (unit : θ ∈ Set.Ioo 0 1) (irr : Irrational θ) (i : ℕ) :
    let S := stage θ i
    let I := cell S.word
    let ρ := if S.keepRight then I.left else I.right
    IsLeast {n : ℕ | 0 < n ∧ n * ρ - ⌊n * θ⌋ ∉ Set.Icc (0 : ℝ) 1} (I.b + I.d) := by
  let S := stage θ i
  let I := cell S.word
  let ρ := if S.keepRight then I.left else I.right
  have ok : S.Valid θ := stage_valid unit irr i
  have pos := tail_position (unimodular S.word) ok.1 S.keepRight
  rw [← ok.2.2] at pos
  have mid := mediant_mem S.word
  have candidate : ρ ∈ Set.Icc I.left I.right := by
    dsimp [ρ]; split <;> constructor <;> first | rfl | exact (mid.1.trans mid.2).le
  have sep : Between θ I.mediant ρ := by
    cases s : S.keepRight
    · exact Or.inl ⟨by simpa [s] using pos.2, by simpa [ρ, s] using mid.2⟩
    · exact Or.inr ⟨by simpa [ρ, s] using mid.1, by simpa [s] using pos.2⟩
  have least := mediant_first (unimodular S.word) (Set.Ioo_subset_Icc_self pos.1) candidate sep
  convert least using 1
  ext n
  exact and_congr_right fun hn => exposure_iff irr ρ hn

/-- Exact counted fits with direct access to the two ratios give the floor digit
and the next Gauss slope, with no carry observations. -/
theorem counted_fit {x y : ℝ} (hy : 1 < y) {k : ℕ} (lo : y ^ k ≤ x) (hi : x < y ^ (k+1)) :
    ⌊(Real.logb x y)⁻¹⌋₊ = k ∧ Real.logb y (x / y ^ k) = (Real.logb x y)⁻¹ - k := by
  have yp : 0 < y := by linarith
  have xp := (pow_pos yp k).trans_le lo
  rw [Real.inv_logb]
  have l := (Real.logb_le_logb hy (pow_pos yp k) xp).mpr lo
  have r := Real.logb_lt_logb hy xp hi
  rw [Real.logb_pow, Real.logb_self_eq_one hy, mul_one] at l r
  constructor
  · apply (Nat.floor_eq_iff (by linarith)).mpr
    exact ⟨l, by simpa using r⟩
  · rw [Real.logb_div xp.ne' (pow_pos yp k).ne', Real.logb_pow, Real.logb_self_eq_one hy, mul_one]

end Landfall.CarryRateDigits
