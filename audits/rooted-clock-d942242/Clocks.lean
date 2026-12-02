import Arithmetic.Partition

namespace Landfall.InternalClocks

noncomputable def otherClock (x : ℝ) := 2 * (x-1) - Real.logb 2 x

theorem normalized : otherClock 1 = 0 ∧ otherClock 2 = 1 := by
  norm_num [otherClock, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

theorem increasing : StrictMonoOn otherClock (Set.Icc 1 2) := by
  intro x hx y hy hxy
  have xpos : 0 < x := zero_lt_one.trans_le hx.1
  have ypos : 0 < y := xpos.trans hxy
  have gt : 1 < y/x := (one_lt_div xpos).2 hxy
  have slope := Real.log_lt_sub_one_of_pos (div_pos ypos xpos) gt.ne'
  rw [Real.log_div ypos.ne' xpos.ne'] at slope
  have dx : y/x - 1 ≤ y-x := by
    rw [sub_le_iff_le_add, div_le_iff₀ xpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hx.1)]
  have lower := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
  have twice : 1 ≤ 2 * Real.log 2 := by norm_num at lower; linarith
  have grow := mul_le_mul_of_nonneg_left twice (sub_nonneg.mpr hxy.le)
  have secant : Real.log y - Real.log x < (2 * (y-x)) * Real.log 2 := by
    linarith only [slope, dx, grow]
  have h := (div_lt_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).2 secant
  rw [sub_div] at h
  unfold otherClock Real.logb
  linarith

theorem same_cell_tolerances (p : Probes) (a b τ : ℝ) :
    CanFit (fun u v => otherClock (p.sample a b u v) - (p.sample a b u v - 1)) τ ↔
    CanFit (p.target a b) τ := by
  rw [canFit_iff, canFit_iff]
  have negated : discrepancy (fun u v => otherClock (p.sample a b u v) - (p.sample a b u v - 1)) =
      - discrepancy (p.target a b) := by
    unfold discrepancy otherClock Probes.target correction
    ring
  rw [negated, abs_neg]

theorem same_partition_tolerances {n : ℕ} (P : Partition n) (p : Probes) (τ : ℝ) :
    (∃ c : Fin n → Charges, ∀ i,
      Fits (fun u v => let z := p.sample (P.vertex i.castSucc) (P.vertex i.succ) u v
                       otherClock z - (z-1)) (c i).score τ) ↔ P.Admits p τ := by
  change (∃ c : Fin n → Charges, ∀ i, Fits _ (c i).score τ) ↔ (∃ c : Fin n → Charges, ∀ i, Fits _ (c i).score τ)
  constructor
  · intro ⟨c, h⟩
    have h' (i : Fin n) := (same_cell_tolerances p (P.vertex i.castSucc) (P.vertex i.succ) τ).1 ⟨c i, h i⟩
    exact ⟨fun i => (h' i).choose, fun i => (h' i).choose_spec⟩
  · intro ⟨c, h⟩
    have h' (i : Fin n) := (same_cell_tolerances p (P.vertex i.castSucc) (P.vertex i.succ) τ).2 ⟨c i, h i⟩
    exact ⟨fun i => (h' i).choose, fun i => (h' i).choose_spec⟩

theorem halfway :
    Real.logb 2 (Real.sqrt 2) = 1/2 ∧
    otherClock (Real.sqrt 2) = 2 * Real.sqrt 2 - 5/2 ∧ otherClock (Real.sqrt 2) < 1/2 := by
  have half : Real.logb 2 (Real.sqrt 2) = 1/2 := by
    rw [Real.logb, Real.log_sqrt (by norm_num)]
    field_simp [(Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne']
  refine ⟨half, ?_, ?_⟩ <;> rw [otherClock, half]
  · ring
  · have small : Real.sqrt 2 < 3/2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith

end Landfall.InternalClocks
