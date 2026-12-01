import Arithmetic.OuterCylinder

/-! Two weightings of the prefix-free completed words of the outer-cylinder reader. -/
namespace Landfall.ReleaseMass

open OuterCylinder Filter
open scoped Topology BigOperators

noncomputable def width (n : ℕ) : ℝ := 1 / 2^(n+2)

private theorem width_half (n : ℕ) : width (n+1) = width n / 2 := by
  simp [width, show n+1+2 = n+2+1 by omega, pow_succ]; ring

private theorem base_pos (u : Bool) : 0 < base u := by cases u <;> norm_num [base]
private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private theorem endpoints (u : Bool) (n : ℕ) :
    let w := completed u n
    ReadingPair.mark w = base u + width (n+1) ∧ SquareCarry.edge w.length (Reader.address w + 1) = base u + width n := by
  let w := completed u n
  have len : w.length = n+1+2 := by simp [w, completed]
  have left : ReadingPair.mark w = base u + width (n+1) := by
    change SquareCarry.edge (waiting u n ++ [true]).length (Reader.address (waiting u n ++ [true])) = _
    rw [LastBit.edge_snoc, ← ReadingPair.mark, waiting_mark]
    simp [LastBit.spacing, width, show n+2+1 = n+1+2 by omega]
  refine ⟨left, ?_⟩
  change SquareCarry.edge w.length (Reader.address w+1) = _
  calc
    _ = ReadingPair.mark w + 1 / 2^w.length := by simp [ReadingPair.mark, SquareCarry.edge, add_div, add_assoc]
    _ = base u + width (n+1) + width (n+1) := by rw [left, len]; rfl
    _ = _ := by rw [width_half]; ring

theorem completed_cylinder (u : Bool) (n : ℕ) :
    let w := completed u n
    SquareCarry.cylinder w.length (Reader.address w) = Set.Ico (base u + width (n+1)) (base u + width n) := by
  exact congrArg₂ Set.Ico (endpoints u n).1 (endpoints u n).2

noncomputable def fair (w : List Bool) : ℝ := 1 / 2^w.length
noncomputable def rooted (w : List Bool) : ℝ :=
  Real.logb 2 (SquareCarry.edge w.length (Reader.address w + 1) / ReadingPair.mark w)

/-- Logarithmic measure still waiting after n eligible ticks in this outer cylinder. -/
noncomputable def tailMass (u : Bool) (n : ℕ) := Real.logb 2 ((base u + width n) / base u)

private theorem fair_step (u : Bool) (n : ℕ) :
    fair (completed u n) = width n - width (n+1) := by
  have h : fair (completed u n) = width (n+1) := by simp [fair, completed, width]
  rw [h, width_half]; ring

private theorem rooted_step (u : Bool) (n : ℕ) :
    rooted (completed u n) = tailMass u n - tailMass u (n+1) := by
  have bp := base_pos u
  have a := add_pos bp (width_pos n)
  have b := add_pos bp (width_pos (n+1))
  rw [rooted, (endpoints u n).1, (endpoints u n).2]
  simp only [tailMass, Real.logb_div a.ne' b.ne', Real.logb_div a.ne' bp.ne', Real.logb_div b.ne' bp.ne']
  ring

theorem outer_rooted_total :
    tailMass false 0 = Real.logb 2 (5/4) ∧ tailMass true 0 = Real.logb 2 (8/7) ∧
    Real.logb 2 (5/4) + Real.logb 2 (8/7) = Real.logb 2 (10/7) := by
  refine ⟨by norm_num [tailMass, base, width], by norm_num [tailMass, base, width], ?_⟩
  rw [← Real.logb_mul (by norm_num) (by norm_num)]
  norm_num

theorem fair_partial (N : ℕ) :
    (∑ n ∈ Finset.range N, (fair (completed false n) + fair (completed true n))) = 1/2 - 2*width N := by
  induction N with
  | zero => norm_num [width]
  | succ n ih => rw [Finset.sum_range_succ, ih, fair_step, fair_step]; ring

theorem rooted_partial (N : ℕ) :
    (∑ n ∈ Finset.range N, (rooted (completed false n) + rooted (completed true n))) =
      Real.logb 2 (10/7) - (tailMass false N + tailMass true N) := by
  induction N with
  | zero => simp [outer_rooted_total.1, outer_rooted_total.2.1, outer_rooted_total.2.2]
  | succ n ih => rw [Finset.sum_range_succ, ih, rooted_step, rooted_step]; ring

private theorem width_vanishes : Tendsto width atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
  convert h.mul_const (1/4:ℝ) using 1
  · ext n; simp [width, pow_add]; ring
  · norm_num

theorem rooted_tail_vanishes (u : Bool) : Tendsto (tailMass u) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := base u)).add width_vanishes).div_const (base u)
  have ratio : Tendsto (fun n => (base u + width n) / base u) atTop (𝓝 1) := by
    simpa [(base_pos u).ne'] using h
  change Tendsto (fun n => Real.logb 2 ((base u + width n) / base u)) atTop (𝓝 0)
  simpa using ratio.logb (b := 2) (by norm_num)

theorem fair_kraft_mass :
    HasSum (fun n => fair (completed false n) + fair (completed true n)) (1/2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold fair; positivity) _).mpr
  simp_rw [fair_partial]
  simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub (width_vanishes.const_mul 2)

theorem rooted_cylinder_mass :
    HasSum (fun n => rooted (completed false n) + rooted (completed true n)) (Real.logb 2 (10/7)) := by
  have pos (u : Bool) (n : ℕ) : 0 ≤ rooted (completed u n) := by
    rw [rooted, (endpoints u n).1, (endpoints u n).2]
    apply Real.logb_nonneg (by norm_num)
    apply (one_le_div (add_pos (base_pos u) (width_pos _))).mpr
    rw [width_half]
    linarith [width_pos n]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => add_nonneg (pos false n) (pos true n)) _).mpr
  simp_rw [rooted_partial]
  simpa using (tendsto_const_nhds (x := Real.logb 2 (10/7))).sub
    ((rooted_tail_vanishes false).add (rooted_tail_vanishes true))

end Landfall.ReleaseMass
