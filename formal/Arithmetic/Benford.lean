import Arithmetic.Merge
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Landfall

/-- The correction to the affine coordinate on the closed binade [1, 2]. -/
noncomputable def correction (x : ℝ) : ℝ := Real.logb 2 x - (x - 1)

structure Probes where
  α : ℝ
  β : ℝ
  prefix_pos : 0 < α
  suffix_pos : 0 < β
  inside : α + β ≤ 1

namespace Probes

def sample (p : Probes) (a b : ℝ) (u v : Bool) : ℝ :=
  a + ((if u then p.α else 0) + (if v then p.β else 0)) * (b - a)

theorem sample_mem (p : Probes) {a b : ℝ} (hab : a ≤ b) (u v : Bool) :
    p.sample a b u v ∈ Set.Icc a b := by
  let s := (if u then p.α else 0) + (if v then p.β else 0)
  have hs : 0 ≤ s ∧ s ≤ 1 := by
    constructor <;> cases u <;> cases v <;> dsimp [s] <;>
      linarith [p.prefix_pos, p.suffix_pos, p.inside]
  change a ≤ a + s * (b - a) ∧ a + s * (b - a) ≤ b
  constructor
  · linarith [mul_nonneg hs.1 (sub_nonneg.mpr hab)]
  · linarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hab)]

noncomputable def target (p : Probes) (a b : ℝ) : Table :=
  fun u v => correction (p.sample a b u v)

/-- Multiplicative discrepancy as a function of the relative cell width h = b/a - 1. -/
noncomputable def factor (p : Probes) (h : ℝ) : ℝ :=
  1 + p.α * p.β * (h ^ 2 / (1 + (p.α + p.β) * h))

noncomputable def loss (p : Probes) (h : ℝ) : ℝ := Real.logb 2 (p.factor h) / 4

private theorem denom_pos (p : Probes) {h : ℝ} (hh : 0 ≤ h) : 0 < 1 + (p.α + p.β) * h :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (add_pos p.prefix_pos p.suffix_pos).le hh)

theorem one_le_factor (p : Probes) {h : ℝ} (hh : 0 ≤ h) : 1 ≤ p.factor h := by
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos p.prefix_pos p.suffix_pos).le
    (div_nonneg (sq_nonneg _) (p.denom_pos hh).le))

theorem loss_strictMono (p : Probes) : StrictMonoOn p.loss (Set.Ici 0) := by
  intro h hh k hk hhk
  have hh' : 0 ≤ h := hh
  have hk' : 0 < k := lt_of_le_of_lt hh' hhk
  have hs := add_pos p.prefix_pos p.suffix_pos
  have hfrac : h ^ 2 / (1 + (p.α + p.β) * h) < k ^ 2 / (1 + (p.α + p.β) * k) := by
    apply (div_lt_div_iff₀ (p.denom_pos hh') (p.denom_pos hk'.le)).mpr
    have hprod := mul_pos (sub_pos.mpr hhk)
      (show 0 < k + h + (p.α + p.β) * k * h from
        add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hk' hh')
          (mul_nonneg (mul_pos hs hk').le hh'))
    linarith only [hprod]
  have hfactor : p.factor h < p.factor k :=
    add_lt_add_right (mul_lt_mul_of_pos_left hfrac (mul_pos p.prefix_pos p.suffix_pos)) 1
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)
    (lt_of_lt_of_le zero_lt_one (p.one_le_factor hh')) (lt_of_lt_of_le zero_lt_one
      (p.one_le_factor hk'.le)) hfactor

theorem discrepancy_target (p : Probes) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    discrepancy (p.target a b) = Real.logb 2 (p.factor (b / a - 1)) := by
  let h := b / a - 1
  have hh : 0 ≤ h := sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by simpa using hab))
  have hgap : b - a = a * h := by dsimp [h]; field_simp
  have hx (s : ℝ) (hs : 0 ≤ s) : 0 < 1 + s * h :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs hh)
  have hα := hx p.α p.prefix_pos.le
  have hβ := hx p.β p.suffix_pos.le
  have hsum := p.denom_pos hh
  have hfactor : p.factor h =
      (1 + p.α * h) * (1 + p.β * h) / (1 + (p.α + p.β) * h) := by
    apply (eq_div_iff hsum.ne').mpr
    rw [factor, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hsum.ne']
    ring
  have hpoint (s : ℝ) : a + s * (b - a) = a * (1 + s * h) := by rw [hgap]; ring
  change discrepancy (p.target a b) = Real.logb 2 (p.factor h)
  rw [hfactor]
  simp only [discrepancy, target, sample, correction, if_true, Bool.false_eq_true, if_false,
    add_zero, zero_add, zero_mul]
  rw [hpoint p.α, hpoint p.β, hpoint (p.α + p.β)]
  simp only [Real.logb_div (mul_pos hα hβ).ne' hsum.ne', Real.logb_mul hα.ne' hβ.ne',
    Real.logb_mul ha.ne' hα.ne', Real.logb_mul ha.ne' hβ.ne',
    Real.logb_mul ha.ne' hsum.ne']
  ring

theorem canFit_cell_iff (p : Probes) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (τ : ℝ) :
    CanFit (p.target a b) τ ↔ p.loss (b / a - 1) ≤ τ := by
  have hh : 0 ≤ b / a - 1 := sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by simpa using hab))
  rw [canFit_iff, p.discrepancy_target ha hab, abs_of_nonneg]
  · rfl
  · exact Real.logb_nonneg (by norm_num) (p.one_le_factor hh)

theorem discrepancy_pos (p : Probes) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < discrepancy (p.target a b) := by
  have hh : 0 < b / a - 1 := sub_pos.mpr ((lt_div_iff₀ ha).mpr (by simpa using hab))
  rw [p.discrepancy_target ha hab.le]
  apply Real.logb_pos (by norm_num)
  exact lt_add_of_pos_right _ (mul_pos (mul_pos p.prefix_pos p.suffix_pos)
    (div_pos (sq_pos_of_pos hh) (p.denom_pos hh.le)))

end Probes
end Landfall
