import ActuatorContact
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Terminal translations measured in turns. A copy of the issued 01 piece
adds its actual reading. Replaying it is a candidate movement permission. -/
namespace Landfall.IssuedRotation

open AfterRelease Rendezvous RefinedTravel ReportDeadline ContactCriterion FeedbackRegisters
local notation "L" => Real.logb 2

private theorem logb_zpow (x : ℝ) (k : ℤ) : L (x ^ k) = k * L x := by
  simp only [Real.logb, Real.log_zpow, mul_div_assoc]

/-- A prime in x which occurs in neither y nor the base detects any putative
relation log₂ x = m log₂ y + r. Clearing the denominator of r gives an
equality of positive rationals, even for negative m or r. -/
private theorem missing_prime {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : 0 < x) (hy : 0 < y) (vx : padicValRat p x ≠ 0)
    (vy : padicValRat p y = 0) (vbase : padicValRat p 2 = 0) (m : ℤ) (r : ℚ) :
    L (x : ℝ) ≠ m * L (y : ℝ) + r := by
  intro relation
  have denom : (r : ℝ) * r.den = r.num := by
    rw [Rat.cast_def]
    field_simp [Nat.cast_ne_zero.mpr r.den_nz]
  have equal : x ^ r.den = y ^ (m * (r.den : ℤ)) * (2 : ℚ) ^ r.num := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    apply Real.logb_injOn_pos (by norm_num : 1 < (2 : ℝ))
    · apply Set.mem_Ioi.mpr
      positivity
    · apply Set.mem_Ioi.mpr
      positivity
    rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
      logb_zpow, logb_zpow, Real.logb_self_eq_one (by norm_num), relation]
    push_cast
    linear_combination denom
  have valuation := congrArg (padicValRat p) equal
  rw [padicValRat.pow, padicValRat.mul (zpow_ne_zero _ hy.ne') (zpow_ne_zero _ (by decide)),
    padicValRat.zpow, padicValRat.zpow, vy, vbase] at valuation
  simp [vx] at valuation

theorem issued_irrational : Irrational d0 := by
  rintro ⟨r, eq⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := missing_prime (p := 3) (x := 3/2) (y := 1) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 (2*r)
  push_cast at h
  unfold d0 at eq
  apply h
  linarith

/-- Density already holds for forward copies starting with zero copies. -/
theorem forward_copies_dense :
    DenseRange (fun k : ℕ => k • (value issued : Wheel)) := by
  rw [issue_and_peg.2.2.1, ← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
  simpa using issued_irrational

/-- Allow any signed number of copies and even any rational extra displacement.
At the inserted midpoint no such terminal position is the peg, modulo one. -/
theorem copies_plus_rational_miss (m : ℤ) (q : ℚ) :
    ¬ Meets d0 (right inserted + (m * value issued + q)) outer := by
  rw [issue_and_peg.2.2.1, terminal_iff, needed, inserted_arrival, sub_sub_cancel]
  intro hit
  have zero : ((gap - (m * d0 + q) : ℝ) : Wheel) = 0 := by
    rw [AddCircle.coe_sub, ← hit, sub_self]
  obtain ⟨w, winding⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp zero
  simp only [zsmul_eq_mul, mul_one] at winding
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := missing_prime (p := 5) (x := 25/24) (y := 3/2) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m (2*(q+w))
  push_cast at h
  apply h
  unfold gap d0 at winding
  linear_combination -2 * winding - refined_balance.1

/-- Even intermediate positions of a forward traversal cannot reach the
inserted peg if the entire rational command fits the original sharp budget. -/
theorem budgeted_rational_traversal {q : ℚ} (budget : (q : ℝ) ≤ gap)
    {v : ℝ} (along : v ∈ Set.Icc 0 (q : ℝ)) :
    ¬ Meets d0 (right inserted + v) outer := by
  intro hit
  have eq := (forward_iff (P := inserted) (by simp [inserted, partialGrid, coarse])
    ⟨along.1, along.2.trans budget⟩).mp hit
  rw [needed, inserted_arrival, sub_sub_cancel] at eq
  exact ActuatorContact.gap_irrational.ne_rat q (le_antisymm (eq ▸ along.2) budget)

/-- A slightly larger dyadic command illustrates crossing without terminal
contact. The parameter witnesses a point of a stipulated continuous motion. -/
theorem crossing_with_one_32nd :
    gap < 1/32 ∧
    (∃ s ∈ Set.Ioo (0 : ℝ) 1, Meets d0 (right inserted + s * (1/32)) outer) ∧
    ¬ Meets d0 (right inserted + 1/32) outer := by
  have bound := lt_of_not_ge ((Pulse.powers_le_iff 25 24 16 1 (by decide) (by decide)).not.mp
    (by decide +kernel))
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at bound
  have upper : gap < 1/32 := by unfold gap d0; linarith [refined_balance.1]
  refine ⟨upper, ⟨32*gap, ⟨by linarith [show 0 < gap from sub_pos.mpr decoded_correction.2],
    by linarith⟩, ?_⟩, ?_⟩
  · rw [terminal_iff, needed, inserted_arrival, sub_sub_cancel]
    exact congrArg (fun x : ℝ => (x : Wheel)) (by ring)
  · simpa using ActuatorContact.rational_misses (1/32)

#print axioms forward_copies_dense
#print axioms copies_plus_rational_miss
#print axioms budgeted_rational_traversal
#print axioms crossing_with_one_32nd

end Landfall.IssuedRotation
