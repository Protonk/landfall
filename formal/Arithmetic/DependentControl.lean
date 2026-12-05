import Arithmetic.DenseChecks
import Arithmetic.Pulse
import Mathlib.Algebra.MvPolynomial.Eval

/-! A polynomial relation between the multiplier and the stride on a walk
that has both dense-check recognition and the autonomous carry obstruction. -/
namespace Landfall.DependentControl

open CarryClock DenseChecks Set

local notation "L" => Real.logb 2

private theorem sum_increasing : StrictMonoOn (fun x => (x - 1) + L x) (Ioo 1 2) :=
  fun _ hx _ _ hxy => add_lt_add (sub_lt_sub_right hxy 1)
    (Real.logb_lt_logb (by norm_num) (zero_lt_one.trans hx.1) hxy)

/-- The affine reading plus the logarithmic reading crosses one exactly once. -/
theorem existsUnique_multiplier : ∃! m : ℝ, m ∈ Ioo 1 2 ∧ (m - 1) + L m = 1 := by
  let F (x : ℝ) := (x - 1) + L x
  have cont : ContinuousOn F (Icc 1 2) :=
    (continuous_id.continuousOn.sub continuousOn_const).add
      (Real.continuousOn_logb.mono fun x hx => (zero_lt_one.trans_le hx.1).ne')
  have between : (1 : ℝ) ∈ Ioo (F 1) (F 2) := by norm_num [F, Real.logb_self_eq_one]
  obtain ⟨m, hm, h⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) cont between
  exact ⟨m, ⟨hm, h⟩, fun y hy => sum_increasing.injOn hy.1 hm (hy.2.trans h.symm)⟩

noncomputable def multiplier : ℝ := existsUnique_multiplier.exists.choose

theorem multiplier_spec : multiplier ∈ Ioo 1 2 ∧ (multiplier - 1) + L multiplier = 1 :=
  existsUnique_multiplier.exists.choose_spec

/-- A rational stride would give a rational multiplier strictly inside the binade. -/
theorem stride_irrational : Irrational (L multiplier) := by
  rintro ⟨r, hr⟩
  have eq : ((2 - r : ℚ) : ℝ) = multiplier := by
    push_cast
    linarith [multiplier_spec.2]
  have lo : (1 : ℝ) < ((2 - r : ℚ) : ℝ) := eq ▸ multiplier_spec.1.1
  have hi : ((2 - r : ℚ) : ℝ) < 2 := eq ▸ multiplier_spec.1.2
  have irr := rational_factor (q := 2 - r) (by exact_mod_cast lo) (by exact_mod_cast hi)
  rw [eq] at irr
  exact irr ⟨r, hr⟩

/-- X + Y - 2 over the rationals. -/
noncomputable def relation : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.X 1 - 2

theorem polynomial_relation :
    relation ≠ 0 ∧ MvPolynomial.aeval ![multiplier, L multiplier] relation = 0 := by
  constructor
  · intro zero
    have h := congrArg (MvPolynomial.eval fun _ : Fin 2 => (0 : ℚ)) zero
    simp only [relation, map_sub, map_add, MvPolynomial.eval_X, map_ofNat, map_zero] at h
    norm_num at h
  · simp [relation]
    linarith [multiplier_spec.2]

theorem recognizes_iff_dense (N : Set ℕ) : Recognizes multiplier N ↔ DenselyChecked multiplier N :=
  DenseChecks.recognizes_iff_dense ⟨multiplier_spec.1.1.le, multiplier_spec.1.2⟩ stride_irrational N

/-- The device advances once per multiplication and emits from its state alone. -/
theorem no_carry_predictor {σ : Type} [Finite σ] (next : σ → σ) (start : σ) (emit : σ → ℕ) :
    ∃ n, emit (next^[n] start) ≠ carry multiplier (orbit multiplier n) := by
  obtain ⟨i, j, _, merge, t, diff⟩ := finite_machine_merges next start
    ⟨multiplier_spec.1.1.le, multiplier_spec.1.2⟩ stride_irrational
  by_contra h
  push Not at h
  apply diff
  rw [← h, ← h, Nat.add_comm i t, Nat.add_comm j t, Function.iterate_add_apply,
    Function.iterate_add_apply, merge]

/-- Rational bounds narrow enough to check both kinds of halving return. -/
theorem multiplier_bounds : 10 / 7 < multiplier ∧ multiplier < 51 / 35 := by
  have low := lt_of_not_ge (mt (Pulse.powers_le_iff 10 7 7 4 (by decide) (by decide)).mpr (by decide))
  have high := (Pulse.powers_lt_iff 51 35 35 19 (by decide) (by decide)).mp (by decide +kernel)
  norm_num at low high
  constructor
  · apply (sum_increasing.lt_iff_lt (by norm_num : (10 / 7 : ℝ) ∈ Ioo 1 2) multiplier_spec.1).mp
    linarith [multiplier_spec.2]
  · apply (sum_increasing.lt_iff_lt multiplier_spec.1 (by norm_num : (51 / 35 : ℝ) ∈ Ioo 1 2)).mp
    linarith [multiplier_spec.2]

end Landfall.DependentControl
