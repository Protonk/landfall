import Arithmetic.SlideRule
import Arithmetic.Benford

namespace Landfall

noncomputable def sixProbes : Probes := ⟨48 / 64, 15 / 64, by norm_num, by norm_num, by norm_num⟩

noncomputable def sixTarget : Table := fun u v =>
  correction (1 + (Reader.address (Reader.word u v) : ℝ) / 64)

theorem sixTarget_eq : sixTarget = sixProbes.target 1 2 := by
  funext u v
  cases u <;> cases v <;>
    norm_num [sixTarget, Reader.address, Reader.word, Probes.target, Probes.sample, sixProbes,
      List.foldl, Bool.toNat]

/-- Sharp tolerance over the four selected six-bit inputs with real layer-dependent charges. -/
theorem sixBit_optimum (τ : ℝ) :
    (∃ w, Fits sixTarget (Reader.score w) τ) ↔ Real.logb 2 (553 / 508) / 4 ≤ τ := by
  rw [Reader.canFit_sixBits_iff, sixTarget_eq,
    sixProbes.canFit_cell_iff (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num [Probes.loss, Probes.factor, sixProbes]

/-- With only the routing bit observable, a different cut reproduces all 64 answers. -/
theorem sixBit_same_routing :
    (181 / 128 : ℝ) < Real.sqrt 2 ∧ ∀ j : Fin 64,
      (1 + (j.val : ℝ) / 64 < Real.sqrt 2 ↔ 1 + (j.val : ℝ) / 64 < 181 / 128) := by
  have lo : (181 / 128 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi : Real.sqrt 2 < (91 / 64 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨lo, fun j => ⟨?_, fun h => h.trans lo⟩⟩
  intro h
  have hr : (j.val : ℝ) < 27 := by linarith [h.trans hi]
  have hn : j.val < 27 := by exact_mod_cast hr
  have hj : (j.val : ℝ) ≤ 26 := by exact_mod_cast Nat.le_of_lt_succ hn
  linarith

end Landfall
