import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Landfall

abbrev Table := Bool → Bool → ℝ

def Fits (target score : Table) (τ : ℝ) : Prop :=
  ∀ u v, |target u v - score u v| ≤ τ

structure Charges where
  row : Bool → ℝ
  col : Bool → ℝ

def Charges.score (c : Charges) : Table := fun u v => c.row u + c.col v

def discrepancy (t : Table) : ℝ :=
  t true false + t false true - t false false - t true true

/-- The first charge depends only on the prefix. Both prefixes share the second charge. -/
def CanFit (t : Table) (τ : ℝ) : Prop := ∃ c : Charges, Fits t c.score τ

/-- Move the diagonals up and the off-diagonals down by the signed discrepancy / 4. -/
noncomputable def balancingCharges (t : Table) : Charges where
  row u := if u then t true false - discrepancy t / 4 else t false false + discrepancy t / 4
  col v := if v then t false true - t false false - discrepancy t / 2 else 0

theorem canFit_iff (t : Table) (τ : ℝ) :
    CanFit t τ ↔ |discrepancy t| / 4 ≤ τ := by
  constructor
  · rintro ⟨c, hc⟩
    have h00 := abs_le.mp (hc false false)
    have h01 := abs_le.mp (hc false true)
    have h10 := abs_le.mp (hc true false)
    have h11 := abs_le.mp (hc true true)
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply abs_le.mpr
    dsimp [Charges.score, discrepancy] at *
    constructor <;> linarith [h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]
  · intro h
    have bounds := abs_le.mp ((div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp h)
    refine ⟨balancingCharges t, ?_⟩
    intro u v
    cases u <;> cases v <;> apply abs_le.mpr <;>
      simp only [balancingCharges, Charges.score, Bool.false_eq_true, if_false, if_true,
        add_zero] <;> constructor <;> unfold discrepancy at * <;>
      linarith [bounds.1, bounds.2]

/-- Retaining the prefix until the second emission permits an arbitrary continuation table. -/
theorem tagged_exact (t : Table) :
    ∃ (row : Bool → ℝ) (continuation : Table), ∀ u v, row u + continuation u v = t u v :=
  ⟨fun _ => 0, t, fun _ _ => zero_add _⟩

/-- With nonzero discrepancy three of the four equiprobable histories can be hit exactly. -/
theorem three_hit_control (t : Table) (ht : discrepancy t ≠ 0) :
    (∃ c : Charges, (∀ u, c.score u false = t u false) ∧ (∀ v, c.score false v = t false v)) ∧
    (∀ c : Charges, ∃ u v, c.score u v ≠ t u v) := by
  constructor
  · refine ⟨⟨fun u => t u false, fun v => t false v - t false false⟩, ?_, ?_⟩
    · intro u; simp [Charges.score]
    · intro v; dsimp [Charges.score]; ring
  · intro c
    by_contra! all_exact
    apply ht
    unfold discrepancy
    simp_rw [← all_exact]
    dsimp [Charges.score]
    ring

end Landfall
