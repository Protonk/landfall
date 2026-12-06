import Arithmetic.CarryClock
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Count visits on a single cycle of the rounded pure-fifth walk.
Only the comparison with the exact walk uses real numbers. -/
namespace Landfall.NativeCycle

open Finset

/-- The stored state is the numerator of a native mantissa with denominator N. -/
def step (N k : ℕ) : ℕ :=
  if 3 * k < 4 * N then 3 * k / 2 else 3 * k / 4

def halving (N k : ℕ) : ℕ := if 3 * k < 4 * N then 0 else 1

theorem step_mem {N k : ℕ} (hk : N ≤ k ∧ k < 2 * N) :
    N ≤ step N k ∧ step N k < 2 * N := by
  unfold step
  split <;> omega

theorem step_at_seam {N k : ℕ} (h : 3 * k = 4 * N) :
    halving N k = 1 ∧ step N k = N := by
  simp [halving, step, h]

noncomputable def position (N k : ℕ) : ℝ := k / (N : ℝ)

noncomputable def project (N : ℕ) (y : ℝ) : ℝ := position N ⌊N * y⌋₊

private theorem below_seam {N : ℕ} (hN : 0 < N) (k : ℕ) :
    3 / 2 * position N k < 2 ↔ 3 * k < 4 * N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [position, ← mul_div_assoc, div_lt_iff₀ hn]
  have h : (3 : ℝ) * k < 4 * N ↔ 3 * k < 4 * N := by norm_cast
  rw [← h]
  constructor <;> intro hlt <;> linarith

/-- Integer division implements the native floor after the exact normalized multiplication. -/
theorem step_eq_project {N : ℕ} (hN : 0 < N) (k : ℕ) :
    position N (step N k) = project N (CarryClock.step (3 / 2) (position N k)) := by
  unfold step project CarryClock.step
  simp only [below_seam hN]
  congr 1
  have hn : (N : ℝ) ≠ 0 := by positivity
  split_ifs
  · rw [show (N : ℝ) * (3 / 2 * position N k) = ((3 * k : ℕ) : ℝ) / (2 : ℕ) by
          push_cast; unfold position; field_simp,
        Nat.floor_div_eq_div]
  · rw [show (N : ℝ) * (3 / 2 * position N k / 2) = ((3 * k : ℕ) : ℝ) / (4 : ℕ) by
          push_cast; unfold position; field_simp; ring,
        Nat.floor_div_eq_div]

/-- The uniform multiplicative error, including exact arrivals between stored positions. -/
theorem rounding_ratio {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ y / project N y ∧ y / project N y < 1 + 1 / (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hNy : (N : ℝ) ≤ N * y := le_mul_of_one_le_right hn.le hy
  have hlo := Nat.floor_le (hn.le.trans hNy)
  have hhi := Nat.lt_floor_add_one ((N : ℝ) * y)
  have hfloor : N ≤ ⌊N * y⌋₊ := (Nat.le_floor_iff' hN.ne').2 hNy
  have base : 1 ≤ project N y := by
    rw [project, position, le_div_iff₀ hn, one_mul]
    exact_mod_cast hfloor
  have pos := zero_lt_one.trans_le base
  rw [le_div_iff₀ pos, div_lt_iff₀ pos, one_mul, add_mul, one_mul]
  have gap : y < project N y + 1 / (N : ℝ) := by
    rw [project, position, ← add_div, lt_div_iff₀ hn, mul_comm]
    exact hhi
  refine ⟨?_, gap.trans_le (add_le_add_right (le_mul_of_one_le_right (by positivity) base) _)⟩
  rw [project, position, div_le_iff₀ hn]
  simpa only [mul_comm y] using hlo

/-- Distance on the phase circle between any exact arrival and its stored value. -/
theorem phase_error {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : 1 ≤ y) :
    dist (Real.logb 2 y : UnitAddCircle) (Real.logb 2 (project N y) : UnitAddCircle) <
      Real.logb 2 (1 + 1 / (N : ℝ)) := by
  obtain ⟨lo, hi⟩ := rounding_ratio hN hy
  have hy' := zero_lt_one.trans_le hy
  have hr := zero_lt_one.trans_le lo
  have hp : 0 < project N y := (div_pos_iff_of_pos_left hy').mp hr
  have logdiv := Real.logb_div (b := 2) hy'.ne' hp.ne'
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← logdiv]
  calc
    _ ≤ ‖Real.logb 2 (y / project N y)‖ := QuotientAddGroup.norm_mk_le_norm
    _ = Real.logb 2 (y / project N y) := abs_of_nonneg (Real.logb_nonneg (by norm_num) lo)
    _ < _ := Real.logb_lt_logb (by norm_num) hr hi

/-- On an even grid the mark 3/2 is itself a notch. -/
theorem below_three_halves_iff {N k : ℕ} (hEven : Even N) (hk : N ≤ k ∧ k < 2 * N) :
    2 * step N k < 3 * N ↔ halving N k = 1 := by
  obtain ⟨m, hm⟩ := hEven
  unfold step halving
  split_ifs <;> simp only [iff_false, not_lt, iff_true] <;> omega

def orbit (N start : ℕ) : ℕ → ℕ
  | 0 => start
  | i + 1 => step N (orbit N start i)

private theorem orbit_mem {N start : ℕ} (hs : N ≤ start ∧ start < 2 * N) (i : ℕ) :
    N ≤ orbit N start i ∧ orbit N start i < 2 * N := by
  induction i with
  | zero => exact hs
  | succ i ih => exact step_mem ih

/-- Among the first N + 1 positions, two agree and hence have the same continuation. -/
theorem repeats {N start : ℕ} (hs : N ≤ start ∧ start < 2 * N) :
    ∃ i j, i < j ∧ j ≤ N ∧ orbit N start i = orbit N start j := by
  have fewer : (Ico N (2 * N)).card < (range (N + 1)).card := by
    rw [Nat.card_Ico, card_range]
    omega
  obtain ⟨i, hi, j, hj, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to fewer
    (fun i _ => mem_Ico.mpr (orbit_mem hs i))
  rw [mem_range] at hi hj
  rcases ne.lt_or_gt with lt | gt
  · exact ⟨i, j, lt, by omega, eq⟩
  · exact ⟨j, i, gt, by omega, eq.symm⟩

/-- Count arrivals 1 through p strictly below a/b by cross multiplication (b positive). -/
def visitsBelow (N start p a b : ℕ) : ℕ :=
  ((range p).filter fun i => b * orbit N start (i + 1) < a * N).card

def reading (N start p a b : ℕ) : ℚ := visitsBelow N start p a b / (p : ℚ)

def halvings (N start p : ℕ) : ℕ := ∑ i ∈ range p, halving N (orbit N start i)

/-- Counting arrivals also works on a transient segment. On a lap its endpoints coincide. -/
theorem reading_three_halves {N start : ℕ} (hEven : Even N)
    (hs : N ≤ start ∧ start < 2 * N) (p : ℕ) :
    reading N start p 3 2 = halvings N start p / (p : ℚ) := by
  unfold reading visitsBelow halvings
  congr 2
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro i _
  simp only [orbit, below_three_halves_iff hEven (orbit_mem hs i)]
  unfold halving
  split_ifs <;> simp_all

/-- Over a positive closed lap the stored positions cancel from the product of the errors. -/
theorem cycle_product {N start p : ℕ} (hN : 0 < N) (hs : N ≤ start ∧ start < 2 * N)
    (hp : 0 < p) (closed : orbit N start p = start) :
    1 ≤ (3 / 2 : ℝ) ^ p / 2 ^ (halvings N start p) ∧
      (3 / 2 : ℝ) ^ p / 2 ^ (halvings N start p) < (1 + 1 / (N : ℝ)) ^ p := by
  let k := orbit N start
  let x := fun i => position N (k i)
  let c := fun i => halving N (k i)
  let err := fun i => CarryClock.step (3 / 2) (x i) / x (i + 1)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hx (i) : x i ∈ Set.Ico 1 2 := by
    obtain ⟨lo, hi⟩ := orbit_mem hs i
    show 1 ≤ (k i : ℝ) / N ∧ (k i : ℝ) / N < 2
    rw [le_div_iff₀ hn, one_mul, div_lt_iff₀ hn]
    exact_mod_cast And.intro lo hi
  have bounds (i) : 1 ≤ err i ∧ err i < 1 + 1 / (N : ℝ) := by
    have hy := CarryClock.step_mem (by norm_num : (3 / 2 : ℝ) ∈ Set.Ico 1 2) (hx i)
    have h := rounding_ratio hN hy.1
    rwa [← step_eq_project hN (k i)] at h
  have factor (i) : err i = ((3 / 2) * x i) / (2 ^ (c i) * x (i + 1)) := by
    have hc : CarryClock.carry (3 / 2) (x i) = c i := by
      simp only [CarryClock.carry, x, below_seam hN, c, halving]
    have exactStep := CarryClock.step_carry (3 / 2) (x i)
    rw [hc] at exactStep
    unfold err
    rw [← exactStep, mul_comm ((2 : ℝ) ^ c i),
      mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ c i ≠ 0)]
  have x0 : x 0 ≠ 0 := (zero_lt_one.trans_le (hx 0).1).ne'
  have shift : ∏ i ∈ range p, x (i + 1) = ∏ i ∈ range p, x i := by
    have both := (prod_range_succ' x p).symm.trans (prod_range_succ x p)
    have end_eq : x p = x 0 := congrArg (position N) closed
    rw [end_eq] at both
    exact mul_right_cancel₀ x0 both
  have product : ∏ i ∈ range p, err i = (3 / 2 : ℝ) ^ p / 2 ^ (halvings N start p) := by
    simp only [factor, prod_div_distrib, prod_mul_distrib, prod_const, card_range,
      prod_pow_eq_pow_sum, shift]
    rw [← div_pow]
    apply mul_div_mul_right
    exact (prod_pos fun i _ => zero_lt_one.trans_le (hx i).1).ne'
  rw [← product]
  refine ⟨one_le_prod (fun i _ => (bounds i).1), ?_⟩
  simpa only [prod_const, card_range] using
    prod_lt_prod_of_nonempty (fun i _ => zero_lt_one.trans_le (bounds i).1)
      (fun i _ => (bounds i).2) (nonempty_range_iff.mpr hp.ne')

/-- Finite error at the 3/2 label read from the visits on an even-grid lap. -/
theorem three_halves_error {N start p : ℕ} (hN : 0 < N) (hEven : Even N)
    (hs : N ≤ start ∧ start < 2 * N) (hp : 0 < p) (closed : orbit N start p = start) :
    let error := Real.logb 2 (3 / 2) - (reading N start p 3 2 : ℝ)
    0 ≤ error ∧ error < Real.logb 2 (1 + 1 / (N : ℝ)) := by
  obtain ⟨lo, hi⟩ := cycle_product hN hs hp closed
  have hlo := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) lo
  have hhi := Real.logb_lt_logb (b := 2) (by norm_num) (zero_lt_one.trans_le lo) hi
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlo hhi
  rw [Real.logb_pow] at hhi
  dsimp only
  rw [reading_three_halves hEven hs, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  rw [sub_div' pp.ne', le_div_iff₀ pp, div_lt_iff₀ pp]
  constructor <;> linarith

/-- All seven successors, including the return to the start. -/
theorem sixteenths_lap :
    (List.range 8).map (orbit 16 16) = [16, 24, 18, 27, 20, 30, 22, 16] := by decide

theorem sixteenths_counts :
    visitsBelow 16 16 7 5 4 = 2 ∧ visitsBelow 16 16 7 3 2 = 4 := by decide

end Landfall.NativeCycle
