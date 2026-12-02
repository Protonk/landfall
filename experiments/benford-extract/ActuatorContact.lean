import ContactCriterion
import FeedbackRegisters
import Mathlib.NumberTheory.Real.Irrational

/-! Which translations can the actuator realize in finitely many steps? -/
namespace Landfall.ActuatorContact

open AfterRelease Rendezvous RefinedTravel ReportDeadline ContactCriterion FeedbackRegisters PulseFeedback
local notation "L" => Real.logb 2

/-- A rational logarithm m/n would require the odd 25^n to equal 2^m 24^n. -/
theorem gap_irrational : Irrational gap := by
  have logIrr : Irrational (L (25/24)) := by
    rintro ⟨r,eq⟩
    have pos : (0:ℝ) < (r:ℝ) := eq ▸ refined_balance.2
    have num := Int.natAbs_of_nonneg (Rat.num_pos.mpr (Rat.cast_pos.mp pos)).le
    have cast : (r.num.natAbs:ℝ) = (r.num:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) num
    have expo : (r.num.natAbs:ℝ) = r.den * L (25/24) := by
      rw [← eq,Rat.cast_def,cast]
      field_simp [Nat.cast_ne_zero.mpr r.den_nz]
    have lo := Pulse.powers_le_iff 25 24 r.den r.num.natAbs (by decide) (by decide)
    have lt := Pulse.powers_lt_iff 25 24 r.den r.num.natAbs (by decide) (by decide)
    norm_num only [Nat.cast_ofNat] at lo lt
    have powers := le_antisymm (lo.mpr expo.le) (le_of_not_gt (lt.not.mpr expo.not_lt))
    have odd := (show Odd (25:ℕ) by decide).pow (n := r.den)
    have even := ((show Even (24:ℕ) by decide).pow_of_ne_zero r.den_nz).mul_left (2^r.num.natAbs)
    exact (Nat.not_even_iff_odd.mpr odd) (powers ▸ even)
  have half : gap = L (25/24)/2 := by unfold gap d0; linarith [refined_balance.1]
  rw [half]
  simpa using logIrr.div_ratCast (q := (2:ℚ)) (by decide)

/-- Whole turns cannot rescue a rational net displacement. -/
theorem rational_misses (r : ℚ) : ¬ Meets d0 (right inserted + (r:ℝ)) outer := by
  rw [terminal_iff,needed,inserted_arrival,sub_sub_cancel]
  intro hit
  have zero : (((gap - (r:ℝ) : ℝ) : Wheel)) = 0 := by rw [AddCircle.coe_sub,← hit,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp zero
  simp only [zsmul_eq_mul,mul_one] at hn
  apply gap_irrational.ne_rat (r + n)
  push_cast
  linarith

/-- Each reported word supplies its address divided by a power of two.
A finite list has a common power-of-two denominator. -/
theorem finite_dyadic (ws : List (List Bool)) :
    ∃ (m h : ℕ), (ws.map setting).sum = (m:ℚ) / 2^h := by
  induction ws with
  | nil => exact ⟨0,0,by simp⟩
  | cons w ws ih =>
    obtain ⟨m,h,ih⟩ := ih
    refine ⟨Reader.address w * 2^h + m * 2^w.length, w.length + h, ?_⟩
    simp only [List.map_cons,List.sum_cons,ih,setting,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,pow_add]
    field_simp

theorem no_finite_dyadic_contact (ws : List (List Bool)) :
    ¬ Meets d0 (right inserted + (ws.map fun w => value (fromReport w)).sum) outer := by
  have sum : (ws.map fun w => value (fromReport w)).sum = (((ws.map setting).sum : ℚ):ℝ) := by
    induction ws with
    | nil => simp
    | cons w ws ih => simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih,(setting_reading w).2]
  rw [sum]
  exact rational_misses _

end Landfall.ActuatorContact
