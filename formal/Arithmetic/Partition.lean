import Arithmetic.Benford
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

namespace Landfall

/-- An arbitrary strictly increasing real partition of one binade. -/
@[ext] structure Partition (N : ℕ) where
  vertex : Fin (N + 1) → ℝ
  first : vertex 0 = 1
  last : vertex (Fin.last N) = 2
  increasing : StrictMono vertex

namespace Partition

variable {N : ℕ}

theorem vertex_pos (P : Partition N) (k : Fin (N + 1)) : 0 < P.vertex k := by
  have h := P.increasing.monotone (Fin.zero_le k)
  rw [P.first] at h
  exact lt_of_lt_of_le zero_lt_one h

noncomputable def ratio (P : Partition N) (i : Fin N) : ℝ := P.vertex i.succ / P.vertex i.castSucc

theorem one_lt_ratio (P : Partition N) (i : Fin N) : 1 < P.ratio i := by
  apply (lt_div_iff₀ (P.vertex_pos _)).mpr
  simpa using (Fin.strictMono_iff_lt_succ.mp P.increasing i)

/-- Both charges can depend on the supplied cell index. One tolerance covers every probe. -/
def Admits (P : Partition N) (p : Probes) (τ : ℝ) : Prop :=
  ∃ c : Fin N → Charges, ∀ i,
    Fits (p.target (P.vertex i.castSucc) (P.vertex i.succ)) (c i).score τ

theorem admits_iff (P : Partition N) (p : Probes) (τ : ℝ) :
    P.Admits p τ ↔ ∀ i, p.loss (P.ratio i - 1) ≤ τ := by
  have cell := fun i : Fin N => p.canFit_cell_iff (P.vertex_pos i.castSucc)
    (Fin.strictMono_iff_lt_succ.mp P.increasing i).le τ
  constructor
  · rintro ⟨c, hc⟩ i
    exact (cell i).mp ⟨c i, hc i⟩
  · intro h
    have choices := fun i => (cell i).mpr (h i)
    exact ⟨fun i => (choices i).choose, fun i => (choices i).choose_spec⟩

noncomputable def commonRatio (N : ℕ) : ℝ := (2 : ℝ) ^ (1 / (N : ℝ))

theorem commonRatio_gt_one (hN : 0 < N) : 1 < commonRatio N :=
  Real.one_lt_rpow (by norm_num) (by positivity)

theorem commonRatio_pow (N k : ℕ) : commonRatio N ^ k = (2 : ℝ) ^ ((k : ℝ) / N) := by
  rw [commonRatio, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private theorem commonRatio_pow_cells (hN : 0 < N) : commonRatio N ^ N = 2 := by
  rw [commonRatio_pow, div_self (Nat.cast_ne_zero.mpr hN.ne'), Real.rpow_one]

noncomputable def geometric (N : ℕ) (hN : 0 < N) : Partition N where
  vertex k := commonRatio N ^ k.val
  first := pow_zero _
  last := commonRatio_pow_cells hN
  increasing := Fin.strictMono_iff_lt_succ.mpr fun i => by
    change commonRatio N ^ i.val < commonRatio N ^ (i.val + 1)
    rw [pow_succ]
    have hr := commonRatio_gt_one hN
    simpa using (mul_lt_mul_of_pos_left hr (pow_pos (lt_trans zero_lt_one hr) i.val))

theorem geometric_vertex (hN : 0 < N) (k : Fin (N + 1)) :
    (geometric N hN).vertex k = (2 : ℝ) ^ ((k.val : ℝ) / N) :=
  commonRatio_pow N k.val

theorem geometric_ratio (hN : 0 < N) (i : Fin N) : (geometric N hN).ratio i = commonRatio N := by
  change commonRatio N ^ (i.val + 1) / commonRatio N ^ i.val = _
  rw [pow_succ]
  field_simp [(lt_trans zero_lt_one (commonRatio_gt_one hN)).ne']

/-- If each successive ratio is at most the candidate, the normalized vertices decrease
from 1 to 1. This proves rigidity for the original, freely chosen vertices. -/
private theorem eq_geometric_of_ratio_le (P : Partition N) (hN : 0 < N)
    (h : ∀ i, P.ratio i ≤ commonRatio N) : P = geometric N hN := by
  let r := commonRatio N
  have hr : 0 < r := lt_trans zero_lt_one (commonRatio_gt_one hN)
  let y (k : Fin (N + 1)) := P.vertex k / r ^ k.val
  have hanti : Antitone y := Fin.antitone_iff_succ_le.mpr fun i => by
    have hi := (div_le_iff₀ (P.vertex_pos i.castSucc)).mp (h i)
    change P.vertex i.succ / r ^ (i.val + 1) ≤ P.vertex i.castSucc / r ^ i.val
    apply (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).mpr
    rw [pow_succ]
    simpa [r, mul_comm, mul_left_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_right hi (pow_pos hr i.val).le)
  have hfirst : y 0 = 1 := by simp [y, P.first]
  have hlast : y (Fin.last N) = 1 := by simp [y, r, P.last, commonRatio_pow_cells hN]
  apply Partition.ext
  funext k
  have hu := hanti (Fin.zero_le k)
  have hl := hanti (Fin.le_last k)
  rw [hfirst] at hu
  rw [hlast] at hl
  have hy : P.vertex k / r ^ k.val = 1 := le_antisymm hu hl
  change P.vertex k = r ^ k.val
  simpa only [one_mul] using (div_eq_iff (pow_pos hr k.val).ne').mp hy

/-- Exactly one partition admits the candidate tolerance, with actual attaining charges. -/
theorem admits_optimum_iff (P : Partition N) (p : Probes) (hN : 0 < N) :
    P.Admits p (p.loss (commonRatio N - 1)) ↔ P = geometric N hN := by
  rw [P.admits_iff]
  constructor
  · intro h
    apply eq_geometric_of_ratio_le P hN
    intro i
    have hi := (p.loss_strictMono.le_iff_le (sub_nonneg.mpr (P.one_lt_ratio i).le)
      (sub_nonneg.mpr (commonRatio_gt_one hN).le)).mp (h i)
    linarith
  · rintro rfl i
    rw [geometric_ratio]

/-- The displayed tolerance is the least over both partitions and legal charges. -/
theorem minimax (p : Probes) (hN : 0 < N) :
    IsLeast {τ : ℝ | ∃ P : Partition N, P.Admits p τ} (p.loss (commonRatio N - 1)) := by
  constructor
  · exact ⟨geometric N hN, ((geometric N hN).admits_optimum_iff p hN).mpr rfl⟩
  · rintro τ ⟨P, hP⟩
    by_contra! hlt
    have bounds := (P.admits_iff p τ).mp hP
    have heq := (P.admits_optimum_iff p hN).mp ((P.admits_iff p _).mpr
      (fun i => (bounds i).trans hlt.le))
    subst P
    have h := bounds ⟨0, hN⟩
    rw [geometric_ratio] at h
    exact hlt.not_ge h

theorem two_cell_split (P : Partition 2) (p : Probes) :
    P.Admits p (p.loss (commonRatio 2 - 1)) ↔ P.vertex 1 = Real.sqrt 2 := by
  rw [P.admits_optimum_iff p (by decide)]
  have mid : (geometric 2 (by decide)).vertex 1 = Real.sqrt 2 := by
    rw [geometric_vertex, Real.sqrt_eq_rpow]
    norm_num
  constructor
  · rintro rfl
    exact mid
  · intro h
    apply Partition.ext
    funext i
    fin_cases i
    · exact P.first.trans (geometric 2 (by decide)).first.symm
    · exact h.trans mid.symm
    · exact P.last.trans (geometric 2 (by decide)).last.symm

end Partition
end Landfall
