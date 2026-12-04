import Arithmetic.ChangeEvaluation
import Arithmetic.Join

/-! Reuse encounters for the Gauss–Minkowski branch, written against the maintained
library at `73a519b`. Nothing here is part of the audited inventory.

    (cd formal && lake env lean -DwarningAsError=true ../audits/gauss-minkowski-reuse/Encounters.lean)

Each section is one attempt to call the new modules from outside. The section comment says
what the attempt needed that the library did not offer. -/

namespace Landfall.GaussMinkowskiReuse

open SternBrocot

/-! ## 1. The table for the walk by three halves, through the general theorems

The library proves no row of the table. `arrival` is a real-number walk, so `decide` cannot
run the receiver on it. Each row needs the word, its cell and two power comparisons. -/

private theorem m_mem : (3 / 2 : ℝ) ∈ Set.Ico (1 : ℝ) 2 := by constructor <;> norm_num

/-- A word is the receiver's at tick `N` once two integer power comparisons place the stride
in its cell and the two denominator bounds hold. -/
private theorem row (w : List Bool) (N : ℕ)
    (lo : (2 : ℝ) ^ (cell w).a ≤ (3 / 2) ^ (cell w).b)
    (hi : ((3 : ℝ) / 2) ^ (cell w).d < 2 ^ (cell w).c)
    (reached : max (cell w).b (cell w).d ≤ max 1 N) (before : N < (cell w).b + (cell w).d) :
    CarryCells.read (CarryCells.arrival (3 / 2)) N = w := by
  have two : (1 : ℝ) < 2 := by norm_num
  have hb : (0 : ℝ) < (cell w).b := Nat.cast_pos.mpr (pos w).1
  have hd : (0 : ℝ) < (cell w).d := Nat.cast_pos.mpr (pos w).2
  apply CarryCells.read_of_cell (CarryCells.arrival_produces m_mem) w _ reached before
  constructor
  · have h := (Real.logb_le_logb two (by positivity) (by positivity)).mpr lo
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one two, mul_one] at h
    rw [Cell.left, div_le_iff₀ hb]
    linarith
  · have h := Real.logb_lt_logb two (by positivity) hi
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one two, mul_one] at h
    rw [Cell.right, lt_div_iff₀ hd]
    linarith

theorem tick_12 :
    CarryCells.read (CarryCells.arrival (3 / 2)) 12 = [true, false, false, true, true] :=
  row _ 12 (by norm_num [show cell [true, false, false, true, true] = ⟨7, 12, 3, 5⟩ from rfl])
    (by norm_num [show cell [true, false, false, true, true] = ⟨7, 12, 3, 5⟩ from rfl])
    (by decide) (by decide)

theorem tick_41 :
    CarryCells.read (CarryCells.arrival (3 / 2)) 41 =
      [true, false, false, true, true, false, false, false] :=
  row _ 41
    (by norm_num [show cell [true, false, false, true, true, false, false, false] =
      ⟨7, 12, 24, 41⟩ from rfl])
    (by norm_num [show cell [true, false, false, true, true, false, false, false] =
      ⟨7, 12, 24, 41⟩ from rfl])
    (by decide) (by decide)

theorem tick_53 :
    CarryCells.read (CarryCells.arrival (3 / 2)) 53 =
      [true, false, false, true, true, false, false, false, true] :=
  row _ 53
    (by norm_num [show cell [true, false, false, true, true, false, false, false, true] =
      ⟨31, 53, 24, 41⟩ from rfl])
    (by norm_num [show cell [true, false, false, true, true, false, false, false, true] =
      ⟨31, 53, 24, 41⟩ from rfl])
    (by decide) (by decide)

/-- The only way to obtain a complete report today is to know the word already. -/
theorem reports :
    ChangeEvaluation.CompleteAt (CarryCells.arrival (3 / 2)) 12 [1, 1, 2] ∧
      ChangeEvaluation.CompleteAt (CarryCells.arrival (3 / 2)) 41 [1, 1, 2, 2] ∧
      ChangeEvaluation.CompleteAt (CarryCells.arrival (3 / 2)) 53 [1, 1, 2, 2, 3] :=
  ⟨⟨1, by rw [tick_12]; decide⟩, ⟨2, by rw [tick_41]; decide⟩, ⟨0, by rw [tick_53]; decide⟩⟩

private theorem stride_irrational : Irrational (Real.logb 2 (3 / 2)) := by
  have irr : Irrational (Real.logb 2 ((3 / 2 : ℚ) : ℝ)) :=
    CarryClock.rational_factor (by norm_num) (by norm_num)
  rwa [show ((3 / 2 : ℚ) : ℝ) = 3 / 2 by norm_num] at irr

/-- The retained totals and strict enclosures of the account at ticks 12, 41 and 53. -/
theorem table_rows :
    (ChangeEvaluation.total (CarryCells.read (CarryCells.arrival (3 / 2)) 12) = 5 / 8 ∧
      questionMark (Real.logb 2 (3 / 2)) ∈ Set.Ioo (19 / 32 : ℝ) (5 / 8)) ∧
    (ChangeEvaluation.total (CarryCells.read (CarryCells.arrival (3 / 2)) 41) = 19 / 32 ∧
      questionMark (Real.logb 2 (3 / 2)) ∈ Set.Ioo (19 / 32 : ℝ) (153 / 256)) ∧
    (ChangeEvaluation.total (CarryCells.read (CarryCells.arrival (3 / 2)) 53) = 153 / 256 ∧
      questionMark (Real.logb 2 (3 / 2)) ∈ Set.Ioo (305 / 512 : ℝ) (153 / 256)) := by
  have unit := CarryClock.log_mem m_mem
  have bits := CarryCells.arrival_produces m_mem
  have t12 := (ChangeEvaluation.evaluate_report unit bits reports.1).1
  have t41 := (ChangeEvaluation.evaluate_report unit bits reports.2.1).1
  have t53 := (ChangeEvaluation.evaluate_report unit bits reports.2.2).1
  have o12 : (ChangeEvaluation.ofDigits [1, 1, 2]).origin = 5 / 8 := by
    norm_num [ChangeEvaluation.ofDigits, ChangeEvaluation.Action.compose,
      ChangeEvaluation.Action.apply, ChangeEvaluation.identity, ChangeEvaluation.digit,
      ChangeEvaluation.sign, ChangeEvaluation.weight]
  have o41 : (ChangeEvaluation.ofDigits [1, 1, 2, 2]).origin = 19 / 32 := by
    norm_num [ChangeEvaluation.ofDigits, ChangeEvaluation.Action.compose,
      ChangeEvaluation.Action.apply, ChangeEvaluation.identity, ChangeEvaluation.digit,
      ChangeEvaluation.sign, ChangeEvaluation.weight]
  have o53 : (ChangeEvaluation.ofDigits [1, 1, 2, 2, 3]).origin = 153 / 256 := by
    norm_num [ChangeEvaluation.ofDigits, ChangeEvaluation.Action.compose,
      ChangeEvaluation.Action.apply, ChangeEvaluation.identity, ChangeEvaluation.digit,
      ChangeEvaluation.sign, ChangeEvaluation.weight]
  rw [o12] at t12
  rw [o41] at t41
  rw [o53] at t53
  have e12 := ChangeEvaluation.carry_enclosure unit stride_irrational bits 12
  have e41 := ChangeEvaluation.carry_enclosure unit stride_irrational bits 41
  have e53 := ChangeEvaluation.carry_enclosure unit stride_irrational bits 53
  simp only [t12] at e12
  simp only [t41] at e41
  simp only [t53] at e53
  rw [tick_12] at e12
  rw [tick_41] at e41
  rw [tick_53] at e53
  norm_num [ChangeEvaluation.weight] at e12 e41 e53
  exact ⟨⟨t12, e12⟩, ⟨t41, e41⟩, ⟨t53, e53⟩⟩

/-! ## 2. A tape no slope produces

`read` returns a word for every tape. The Python receiver rejects this one at tick 1. -/

theorem read_accepts_impossible_tape :
    CarryCells.read (fun _ => true) 3 = [true, true] ∧
      ¬ ∃ θ ∈ Set.Ico (0 : ℝ) 1, CarryCells.Produces θ (fun _ => true) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨θ, unit, bits⟩
  have h := bits 0
  have z : ⌊((0 : ℕ) : ℝ) * θ⌋ = 0 := by simp
  have o : ⌊(((0 : ℕ) : ℝ) + 1) * θ⌋ = 0 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith [unit.1, unit.2]
  rw [z, o] at h
  simp at h

/-! ## 3. Off the unit interval

`questionMark` is defined on the line as a supremum over words. Below zero the set is empty
and above one it is everything. `below` and `questionMark_half` repeat private lemmas of
the library (`bounded`, `questionMark_half`). -/

private theorem below (x : ℝ) :
    BddAbove {y : ℝ | ∃ w : List Bool, (cell w).left ≤ x ∧ value w = y} :=
  ⟨1, fun _ ⟨w, _, eq⟩ => eq ▸ (value_mem w).2.le⟩

theorem questionMark_of_neg {x : ℝ} (hx : x < 0) : questionMark x = 0 := by
  unfold questionMark
  have empty : {y : ℝ | ∃ w : List Bool, (cell w).left ≤ x ∧ value w = y} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨w, le, _⟩
    linarith [(left_mem w).1]
  rw [empty, Real.sSup_empty]

theorem questionMark_of_one_le {x : ℝ} (hx : 1 ≤ x) : questionMark x = 1 := by
  have nonempty : {y : ℝ | ∃ w : List Bool, (cell w).left ≤ x ∧ value w = y}.Nonempty :=
    ⟨value [], [], by have := (left_mem []).2; linarith, rfl⟩
  apply le_antisymm
  · apply csSup_le nonempty
    rintro y ⟨w, _, rfl⟩
    exact (value_mem w).2.le
  · rw [← questionMark_equal_children.2.1]
    unfold questionMark
    apply csSup_le_csSup (below x)
    · exact ⟨value [], [], by have := (left_mem []).2; linarith, rfl⟩
    · rintro z ⟨w, lw, rfl⟩
      exact ⟨w, lw.trans hx, rfl⟩

private theorem questionMark_half : questionMark (1 / 2) = 1 / 2 := by
  have h := questionMark_left [true]
  have e : (cell [true]).left = 1 / 2 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.left]
  have v : value [true] = 1 / 2 := by norm_num [value, Reader.address]
  rwa [e, v] at h

/-- The translation law `?(x + 1) = ?(x) + 1` of the classical function fails for this one. -/
theorem no_translation : questionMark (1 / 2 + 1) ≠ questionMark (1 / 2) + 1 := by
  rw [questionMark_of_one_le (by norm_num), questionMark_half]
  norm_num

/-- The functional equation `questionMark_shear` needs its hypothesis. It fails at `2`. -/
theorem shear_fails_at_two : questionMark (2 / (1 + 2)) ≠ questionMark 2 / 2 := by
  rw [questionMark_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  have h := questionMark_left [true, false, true]
  have e : (cell [true, false, true]).left = 3 / 5 := by
    norm_num [cell, Cell.descend, root, Cell.child, Cell.left]
  have v : value [true, false, true] = 5 / 8 := by norm_num [value, Reader.address]
  rw [e, v] at h
  have a : (3 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have b : (2 / (1 + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have mono := questionMark_monotone a b (by norm_num)
  rw [h] at mono
  intro eq
  rw [eq] at mono
  norm_num at mono

/-- Monotone on the whole line. The library states it on the unit interval. -/
theorem questionMark_mono : Monotone questionMark := by
  intro x y le
  rcases lt_or_ge x 0 with neg | nonneg
  · rw [questionMark_of_neg neg]
    rcases lt_or_ge y 0 with yneg | ynonneg
    · rw [questionMark_of_neg yneg]
    · apply le_csSup_of_le (below y)
        ⟨[], by simpa [cell, Cell.descend, root, Cell.left] using ynonneg, rfl⟩
      simp [value, Reader.address]
  · apply csSup_le_csSup (below y)
    · exact ⟨value [], [], by simpa [cell, Cell.descend, root, Cell.left] using nonneg, rfl⟩
    · rintro z ⟨w, lw, rfl⟩
      exact ⟨w, lw.trans le, rfl⟩

/-- The cell from `0/1` to `1/0`, the root of the Stern–Brocot tree, fails the module's
invariant. Its right end reads zero. Its left child is the module's `root`. -/
theorem full_root_excluded :
    ¬ (⟨0, 1, 1, 0⟩ : Cell).Unimodular ∧ (⟨0, 1, 1, 0⟩ : Cell).right = 0 ∧
      ((⟨0, 1, 1, 0⟩ : Cell).child false) = root := by
  refine ⟨fun h => Nat.lt_irrefl 0 h.2.2, by simp [Cell.right], rfl⟩

/-! ## 4. The Gauss map as a function of the point

`questionMark_gauss` takes the digit and both branch inequalities as inputs. No definition
in the library computes a digit from a point in the form another module consumes. -/

theorem questionMark_fract {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    questionMark (Int.fract x⁻¹) = 2 - 2 ^ ⌊x⁻¹⌋₊ * questionMark x := by
  have one_le : 1 ≤ x⁻¹ := (one_le_inv₀ h0).mpr h1
  have kpos : 0 < ⌊x⁻¹⌋₊ := Nat.floor_pos.mpr one_le
  have lo : (⌊x⁻¹⌋₊ : ℝ) ≤ x⁻¹ := Nat.floor_le (by linarith)
  have hi : x⁻¹ < ⌊x⁻¹⌋₊ + 1 := Nat.lt_floor_add_one _
  have kr : (0 : ℝ) < ⌊x⁻¹⌋₊ := Nat.cast_pos.mpr kpos
  have g := (questionMark_gauss kpos (x := x)
    (by rw [div_le_iff₀ (by linarith)]; have := mul_lt_mul_of_pos_left hi h0
        rw [mul_inv_cancel₀ h0.ne'] at this; linarith)
    (by rw [le_div_iff₀ kr]; have := mul_le_mul_of_nonneg_left lo h0.le
        rw [mul_inv_cancel₀ h0.ne'] at this; linarith)).2.2
  have fr : Int.fract x⁻¹ = 1 / x - ⌊x⁻¹⌋₊ := by
    rw [one_div, Int.fract, ← Int.natCast_floor_eq_floor (by linarith : (0 : ℝ) ≤ x⁻¹)]
    simp
  rw [fr, g]

/-- Two fixed points of the accelerated map. Both go through in a few lines. -/
theorem questionMark_golden : questionMark ((Real.sqrt 5 - 1) / 2) = 2 / 3 := by
  have sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have lo : 1 < Real.sqrt 5 := by nlinarith
  have hi : Real.sqrt 5 < 3 := by nlinarith
  have mem : (Real.sqrt 5 - 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith
  have fixed : 1 / (1 + (Real.sqrt 5 - 1) / 2) = (Real.sqrt 5 - 1) / 2 := by
    rw [div_eq_iff (by linarith)]
    nlinarith
  have h := questionMark_flip mem
  rw [fixed] at h
  linarith

theorem questionMark_silver : questionMark (Real.sqrt 2 - 1) = 2 / 5 := by
  have sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have lo : 1 < Real.sqrt 2 := by nlinarith
  have hi : Real.sqrt 2 < 2 := by nlinarith
  have mem : Real.sqrt 2 - 1 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith
  have fixed : 1 / (((2 : ℕ+) : ℝ) + (Real.sqrt 2 - 1)) = Real.sqrt 2 - 1 := by
    push_cast
    rw [div_eq_iff (by linarith)]
    nlinarith
  have h := ChangeEvaluation.inverse_branch 2 mem
  rw [fixed] at h
  norm_num [ChangeEvaluation.Action.apply, ChangeEvaluation.digit, ChangeEvaluation.sign,
    ChangeEvaluation.weight] at h
  linarith

/-! ## 5. The digits of an actual point, a third time

`CarryRateDigits.stage` carries a complete quotient above one and takes `⌊u⌋₊ : ℕ`.
`ChangeEvaluation.fraction` takes `List ℕ+` and a tail in the unit interval. No theorem
joins them, so the series for the reading of an actual irrational point is not in the
library. It follows from `truncation` after a third digit extraction that ignores `stage`. -/

/-- The digit `fraction` wants: a positive natural, with one where the floor is zero. -/
noncomputable def gaussDigit (x : ℝ) : ℕ+ := Nat.toPNat' ⌊x⁻¹⌋₊

noncomputable def gaussTail (x : ℝ) : ℝ := x⁻¹ - ⌊x⁻¹⌋₊

noncomputable def digitsOf : ℕ → ℝ → List ℕ+
  | 0, _ => []
  | n + 1, x => gaussDigit x :: digitsOf n (gaussTail x)

theorem unfold_once {x : ℝ} (unit : x ∈ Set.Ioo (0 : ℝ) 1) (irr : Irrational x) :
    gaussTail x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational (gaussTail x) ∧
      x = 1 / ((gaussDigit x : ℝ) + gaussTail x) := by
  have big : 1 < x⁻¹ := (one_lt_inv₀ unit.1).mpr unit.2
  have kpos : 0 < ⌊x⁻¹⌋₊ := Nat.floor_pos.mpr big.le
  have lo : (⌊x⁻¹⌋₊ : ℝ) ≤ x⁻¹ := Nat.floor_le (by linarith)
  have hi : x⁻¹ < ⌊x⁻¹⌋₊ + 1 := Nat.lt_floor_add_one _
  have irrT : Irrational (gaussTail x) := irr.inv.sub_natCast _
  have ne := irrT.ne_rational 0 1
  have cast : ((gaussDigit x : ℕ+) : ℝ) = ⌊x⁻¹⌋₊ := by
    change (((Nat.toPNat' ⌊x⁻¹⌋₊ : ℕ+) : ℕ) : ℝ) = _
    rw [Nat.toPNat'_coe, if_pos kpos]
  refine ⟨⟨lt_of_le_of_ne (by unfold gaussTail; linarith) (by
      intro eq
      apply ne
      rw [← eq]
      norm_num), by unfold gaussTail; linarith⟩, irrT, ?_⟩
  rw [cast]
  unfold gaussTail
  rw [add_sub_cancel, one_div, inv_inv]

theorem unfold {x : ℝ} (unit : x ∈ Set.Ioo (0 : ℝ) 1) (irr : Irrational x) (n : ℕ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = ChangeEvaluation.fraction (digitsOf n x) t := by
  induction n generalizing x with
  | zero => exact ⟨x, ⟨unit.1.le, unit.2.le⟩, rfl⟩
  | succ n ih =>
    obtain ⟨tu, tirr, eq⟩ := unfold_once unit irr
    obtain ⟨t, ht, rest⟩ := ih tu tirr
    refine ⟨t, ht, ?_⟩
    change x = 1 / ((gaussDigit x : ℝ) + ChangeEvaluation.fraction (digitsOf n (gaussTail x)) t)
    rw [← rest]
    exact eq

private theorem length_digitsOf (n : ℕ) (x : ℝ) : (digitsOf n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [digitsOf, ih]

private theorem length_le_duration (ds : List ℕ+) :
    ds.length ≤ (ChangeEvaluation.ofDigits ds).duration := by
  induction ds with
  | nil => simp [ChangeEvaluation.ofDigits, ChangeEvaluation.identity]
  | cons a ds ih =>
    have := a.pos
    simp only [ChangeEvaluation.ofDigits, ChangeEvaluation.Action.compose,
      ChangeEvaluation.digit, List.length_cons]
    omega

/-- The series for an actual irrational point: `n` digits fix the reading within `1/2^n`. -/
theorem series {x : ℝ} (unit : x ∈ Set.Ioo (0 : ℝ) 1) (irr : Irrational x) (n : ℕ) :
    |questionMark x - (ChangeEvaluation.ofDigits (digitsOf n x)).origin| ≤ (1 / 2 : ℝ) ^ n := by
  obtain ⟨t, ht, eq⟩ := unfold unit irr n
  have bound := ChangeEvaluation.truncation (digitsOf n x) ht
  rw [← eq] at bound
  refine bound.trans ?_
  have le := length_le_duration (digitsOf n x)
  rw [length_digitsOf] at le
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) le

/-! ## 6. Statements the account sources or derives, obtained from the library -/

/-- Every rational in the half-open unit interval is the left end of a cell. The account
lists this among its external theorems. It follows from the carry receiver. -/
theorem rational_is_left_end {p q : ℕ} (hq : 0 < q) (lt : p < q) :
    ∃ w : List Bool, (cell w).left = (p : ℝ) / q := by
  have qr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have unit : (p : ℝ) / q ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one qr).mpr (by exact_mod_cast lt)⟩
  have bits := CarryCells.floorBit_produces unit
  refine ⟨CarryCells.read (CarryCells.floorBit ((p : ℝ) / q)) q, ?_⟩
  have inside := (CarryCells.read_cell unit bits q).1
  have top := (CarryCells.extrema unit bits hq).1.2
  have member : (p : ℝ) / q ∈
      {x : ℝ | ∃ n : ℕ, 0 < n ∧ n ≤ q ∧ (⌊n * ((p : ℝ) / q)⌋ : ℝ) / n = x} := by
    refine ⟨q, hq, le_rfl, ?_⟩
    have : (q : ℝ) * ((p : ℝ) / q) = ((p : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [this, Int.floor_intCast]
    push_cast
    rfl
  exact le_antisymm inside.1 (top member)

/-- So the reading of a rational is a dyadic rational. The library does not state this half. -/
theorem rational_reads_dyadic {p q : ℕ} (hq : 0 < q) (lt : p < q) :
    ∃ j ℓ : ℕ, questionMark ((p : ℝ) / q) = (j : ℝ) / 2 ^ ℓ := by
  obtain ⟨w, eq⟩ := rational_is_left_end hq lt
  exact ⟨Reader.address w, w.length, by rw [← eq, questionMark_left]; rfl⟩

/-- The other half is `CarryCells.qmf_not_dyadic`, which asks for a carry stream that its
conclusion does not mention. -/
theorem irrational_reads_nondyadic {θ : ℝ} (unit : θ ∈ Set.Ico (0 : ℝ) 1) (irr : Irrational θ)
    (p : ℤ) (k : ℕ) : questionMark θ ≠ p / (2 : ℝ) ^ k :=
  CarryCells.qmf_not_dyadic unit irr (CarryCells.floorBit_produces unit) p k

/-- The symmetry the account uses for `∫ x dQ = 1/2`, from the two functional equations. -/
theorem questionMark_symm {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    questionMark (1 - x) = 1 - questionMark x := by
  have low : ∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) (1 / 2) →
      questionMark (1 - y) = 1 - questionMark y := by
    intro y hy
    have one_sub : 0 < 1 - y := by linarith [hy.2]
    have mem : y / (1 - y) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hy.1 one_sub.le, by rw [div_le_one one_sub]; linarith [hy.2]⟩
    have a := questionMark_shear mem
    have b := questionMark_flip mem
    have e1 : y / (1 - y) / (1 + y / (1 - y)) = y := by field_simp; ring
    have e2 : 1 / (1 + y / (1 - y)) = 1 - y := by field_simp; ring
    rw [e1] at a
    rw [e2] at b
    linarith
  rcases le_total x (1 / 2) with h | h
  · exact low x ⟨hx.1, h⟩
  · have := low (1 - x) ⟨by linarith [hx.2], by linarith⟩
    rw [sub_sub_cancel] at this
    linarith

/-! ## 7. The dyadic cell the project already had -/

/-- `SternBrocot.value` and `Join.lower` are one definition under two names. -/
theorem value_is_lower (w : List Bool) : value w = Join.lower w := rfl

/-- In the project's earlier vocabulary the receiver's word is the phase word of the reading. -/
theorem rate_address_is_phaseWord {θ : ℝ} (unit : θ ∈ Set.Ico 0 1) (irr : Irrational θ)
    {bit : ℕ → Bool} (bits : CarryCells.Produces θ bit) (N : ℕ) :
    Pulse.phaseWord (CarryCells.read bit N).length (questionMark θ) = CarryCells.read bit N := by
  obtain ⟨l, r, _⟩ := CarryCells.qmf_prefix unit irr bits N
  set w := CarryCells.read bit N
  have two : (0 : ℝ) < 2 ^ w.length := by positivity
  have top : (Reader.address w : ℝ) + 1 ≤ 2 ^ w.length := by
    exact_mod_cast SquareCarry.address_lt w
  have qpos : 0 ≤ questionMark θ := by
    by_contra neg
    have := mul_neg_of_pos_of_neg two (not_le.mp neg)
    have : (0 : ℝ) ≤ Reader.address w := Nat.cast_nonneg _
    linarith
  have qlt : questionMark θ < 1 := by
    by_contra ge
    have := mul_le_mul_of_nonneg_left (not_lt.mp ge) two.le
    linarith
  rw [Join.phaseWord_iff_cell, Int.fract_eq_self.mpr ⟨qpos, qlt⟩]
  exact ⟨(div_le_iff₀ two).mpr (by linarith), (lt_div_iff₀ two).mpr (by linarith)⟩

end Landfall.GaussMinkowskiReuse

/-! ## 8. Opening both cells of a word at once

`Join.cell w` is the dyadic cell of a word and `SternBrocot.cell w` its mediant cell. -/

section
open Landfall Landfall.SternBrocot Landfall.Join

/--
error: Ambiguous term
  cell
Possible interpretations:
  Join.cell [true] : Set ℝ
  ⏎
  SternBrocot.cell [true] : Cell
-/
#guard_msgs in
#check cell [true]

end

/-! ## 9. A bare `read` with the receiver's namespace open

Applied to a tape the name resolves to the receiver. Alone it is core Lean's. -/

section
open Landfall Landfall.CarryCells

/--
info: MonadReader.read.{u, v} {ρ : outParam (Type u)} {m : Type u → Type v} [self : MonadReader ρ m] : m ρ
-/
#guard_msgs in
#check read

/-- info: CarryCells.read (fun x => true) 3 : List Bool -/
#guard_msgs in
#check read (fun _ => true) 3

end
