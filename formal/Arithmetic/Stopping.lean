import Arithmetic.SquareCarry
import Arithmetic.Partition
import Mathlib.NumberTheory.Real.Irrational

namespace Landfall.SquareCarry

theorem edge_ne_mark (m j : ℕ) : edge m j ≠ Real.sqrt 2 := by
  have h := (irrational_sqrt_two.ne_rat (1 + (j : ℚ) / 2 ^ m)).symm
  simpa [edge] using h

theorem edge_strict (m : ℕ) : StrictMono (edge m) := by
  intro j k hjk
  unfold edge
  gcongr

private theorem edge_width (m j : ℕ) :
    edge m (j + 1) = edge m j + 1 / 2 ^ m := by simp [edge, add_div, add_assoc]

/-- Endpoint carries are computed by integer squares. Equality with √2 is impossible here. -/
def signal (m : ℕ) (j : Fin (2 ^ m)) : Option Bool :=
  if carry m (2 ^ m + j.val) then some true
  else if carry m (2 ^ m + (j.val + 1)) then none else some false

theorem signal_after_two_bits (u : Bool) :
    signal 2 ⟨Reader.address [u, u], address_lt [u, u]⟩ = some u := by
  cases u <;> decide

private theorem signal_true_iff (m : ℕ) (j : Fin (2 ^ m)) :
    signal m j = some true ↔ Real.sqrt 2 ≤ edge m j := by
  simp [signal, carry_at_edge, cutBit]

private theorem signal_false_iff (m : ℕ) (j : Fin (2 ^ m)) :
    signal m j = some false ↔ edge m (j.val + 1) < Real.sqrt 2 := by
  have h := edge_strict m (Nat.lt_succ_self j.val)
  simp [signal, carry_at_edge, cutBit]
  grind

theorem signal_none_iff (m : ℕ) (j : Fin (2 ^ m)) :
    signal m j = none ↔ Real.sqrt 2 ∈ cylinder m j := by
  have hl := edge_ne_mark m j
  have hu := edge_ne_mark m (j.val + 1)
  simp [signal, carry_at_edge, cutBit, cylinder, Set.mem_Ico]
  grind

/-- A side can be signalled precisely when it is common to the whole half-open cylinder. -/
theorem signal_iff_all (m : ℕ) (j : Fin (2 ^ m)) (side : Bool) :
    signal m j = some side ↔ ∀ x ∈ cylinder m j, cutBit (Real.sqrt 2) x = side := by
  have hwidth := edge_strict m (Nat.lt_succ_self j.val)
  have hlo : edge m j ∈ cylinder m j := ⟨le_rfl, hwidth⟩
  cases side with
  | true =>
    rw [signal_true_iff]
    constructor
    · exact fun h x hx => by simp [cutBit, h.trans hx.1]
    · intro h
      simpa [cutBit] using h _ hlo
  | false =>
    rw [signal_false_iff]
    constructor
    · exact fun h x hx => by simp [cutBit, not_le.mpr (hx.2.trans h)]
    · intro h
      have below : edge m j < Real.sqrt 2 := by simpa [cutBit] using h _ hlo
      by_contra! hle
      have hi := lt_of_le_of_ne hle (edge_ne_mark m (j.val + 1)).symm
      have := h _ (show Real.sqrt 2 ∈ cylinder m j from ⟨below.le, hi⟩)
      simp [cutBit] at this

private theorem unique_cell (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 1 2) :
    ∃! j : Fin (2 ^ m), x ∈ cylinder m j := by
  let t := (x - 1) * 2 ^ m
  have hd : (0 : ℝ) < 2 ^ m := by positivity
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hx.1) hd.le
  have htlt : t < ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    have := mul_lt_mul_of_pos_right (show x - 1 < 1 by linarith [hx.2]) hd
    simpa [t] using this
  let k : Fin (2 ^ m) := ⟨⌊t⌋₊, (Nat.floor_lt ht).mpr htlt⟩
  have cell (i : Fin (2 ^ m)) : x ∈ cylinder m i ↔ ⌊t⌋₊ = i.val := by
    rw [Nat.floor_eq_iff ht]
    simp only [cylinder, Set.mem_Ico, edge, Nat.cast_add_one]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨(div_le_iff₀ hd).mp (by linarith), (lt_div_iff₀ hd).mp (by linarith)⟩
    · rintro ⟨hl, hu⟩
      have h1 := (div_le_iff₀ hd).mpr hl
      have h2 := (lt_div_iff₀ hd).mpr hu
      constructor <;> linarith
  exact ⟨k, (cell k).mpr rfl, fun i hi => Fin.ext ((cell i).mp hi).symm⟩

private theorem mark_in_binade : Real.sqrt 2 ∈ Set.Ioo 1 2 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

theorem unique_undecided (m : ℕ) : ∃! j : Fin (2 ^ m), signal m j = none := by
  simp_rw [signal_none_iff]
  exact unique_cell m ⟨mark_in_binade.1.le, mark_in_binade.2⟩

theorem undecided_mantissa (m : ℕ) (j : Fin (2 ^ m)) :
    signal m j = none ↔ Real.sqrt 2 - 1 ∈
      Set.Ico ((j.val : ℝ) / 2 ^ m) ((j.val + 1 : ℝ) / 2 ^ m) := by
  rw [signal_none_iff]
  simp only [cylinder, edge, Set.mem_Ico, Nat.cast_add_one]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

/-- Match the physical carry on every native probe at one precision. Ties go up. -/
def Matches (m : ℕ) (s : ℝ) : Prop :=
  ∀ j : Fin (2 ^ m), cutBit s (edge m j) = carry m (2 ^ m + j.val)

/-- The midpoint of the undecided cylinder is a wrong cut on the next dyadic grid. -/
theorem wrong_at_each_precision (m : ℕ) :
    ∃ k : Fin (2 ^ (m + 1)), edge (m + 1) k ≠ Real.sqrt 2 ∧ Matches m (edge (m + 1) k) := by
  obtain ⟨j, hj, _⟩ := unique_undecided m
  obtain ⟨hlo, hhi⟩ := (signal_none_iff m j).mp hj
  have hlo' := lt_of_le_of_ne hlo (edge_ne_mark m j)
  let k : Fin (2 ^ (m + 1)) := ⟨2 * j.val + 1, by rw [pow_succ]; omega⟩
  have hm : edge (m + 1) k = edge m j + 1 / (2 ^ (m + 1) : ℝ) := by
    simp [edge, k, pow_succ, Nat.cast_add, Nat.cast_mul]
    ring
  have hhalf : 0 < (1 : ℝ) / 2 ^ (m + 1) := by positivity
  have hmidlo : edge m j < edge (m + 1) k := by linarith
  have hmidhi : edge (m + 1) k < edge m (j.val + 1) := by
    rw [hm, edge_width, add_lt_add_iff_left]
    apply one_div_lt_one_div_of_lt (by positivity)
    rw [pow_succ]
    linarith [show (0 : ℝ) < 2 ^ m by positivity]
  refine ⟨k, edge_ne_mark _ _, fun i => ?_⟩
  rw [carry_at_edge]
  by_cases hij : i.val ≤ j.val
  · have hi := (edge_strict m).monotone hij
    simp [cutBit, not_le.mpr (hi.trans_lt hmidlo), not_le.mpr (hi.trans_lt hlo')]
  · have hi := (edge_strict m).monotone (show j.val + 1 ≤ i.val by omega)
    simp [cutBit, hmidhi.le.trans hi, hhi.le.trans hi]

theorem native_between {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ 2) :
    ∃ m, ∃ j : Fin (2 ^ m), x < edge m j ∧ edge m j < y := by
  let mid := (x + y) / 2
  have hgap : 0 < mid - x := by dsimp [mid]; linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (mid - x)) (by norm_num : (1 : ℝ) < 2)
  have hw : (1 : ℝ) / 2 ^ m < mid - x := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [(div_lt_iff₀ hgap).mp hm]
  have hmid : mid ∈ Set.Ico 1 2 := by constructor <;> dsimp [mid] <;> linarith
  obtain ⟨j, ⟨hl, hr⟩, _⟩ := unique_cell m hmid
  rw [edge_width] at hr
  exact ⟨m, j, by linarith, by dsimp [mid] at hl; linarith⟩

/-- Finite native probes alone suffice to witness each side of an undecided cylinder. -/
theorem signal_iff_native (m : ℕ) (j : Fin (2 ^ m)) (side : Bool) :
    signal m j = some side ↔ ∀ d (i : Fin (2 ^ d)), edge d i ∈ cylinder m j →
      carry d (2 ^ d + i.val) = side := by
  constructor
  · intro hs d i hi
    rw [carry_at_edge]
    exact (signal_iff_all m j side).mp hs _ hi
  · intro h
    have left := h m j ⟨le_rfl, edge_strict m (Nat.lt_succ_self j.val)⟩
    rw [carry_at_edge] at left
    cases side
    · rw [signal_false_iff]
      have below : edge m j < Real.sqrt 2 := by simpa [cutBit] using left
      by_contra! hle
      have hi := lt_of_le_of_ne hle (edge_ne_mark m (j.val + 1)).symm
      have hend : edge m (j.val + 1) ≤ 2 := calc
        _ ≤ edge m (2 ^ m) := (edge_strict m).monotone j.isLt
        _ = 2 := by simp [edge]; norm_num
      obtain ⟨d, i, hl, hu⟩ := native_between mark_in_binade.1.le hi hend
      have both := h d i ⟨below.le.trans hl.le, hu⟩
      simp [carry_at_edge, cutBit, hl.le] at both
    · apply (signal_true_iff m j).mpr
      simpa [cutBit] using left

/-- The quantifier over all precisions is inside the quantifier over one fixed cut. -/
theorem fixed_cut_iff (s : ℝ) : (∀ m, Matches m s) ↔ s = Real.sqrt 2 := by
  constructor
  · intro h
    have same (m : ℕ) (j : Fin (2 ^ m)) : s ≤ edge m j ↔ Real.sqrt 2 ≤ edge m j := by
      have he := h m j
      rw [carry_at_edge] at he
      exact decide_eq_decide.mp he
    rcases lt_trichotomy s (Real.sqrt 2) with hs | he | hs
    · obtain ⟨m, j, hl, hu⟩ := native_between (le_max_left 1 s)
        (max_lt mark_in_binade.1 hs) mark_in_binade.2.le
      exact False.elim (hu.not_ge ((same m j).mp ((le_max_right _ _).trans hl.le)))
    · exact he
    · obtain ⟨m, j, hl, hu⟩ := native_between mark_in_binade.1.le
        (lt_min mark_in_binade.2 hs) (min_le_left 2 s)
      exact False.elim ((hu.trans_le (min_le_right _ _)).not_ge ((same m j).mpr hl.le))
  · rintro rfl m j
    exact (carry_at_edge _ _).symm

theorem cut_iff_optimal_split (P : Partition 2) (p : Probes) :
    (∀ m, Matches m (P.vertex 1)) ↔ P.Admits p (p.loss (Partition.commonRatio 2 - 1)) :=
  (fixed_cut_iff _).trans (P.two_cell_split p).symm

end Landfall.SquareCarry
