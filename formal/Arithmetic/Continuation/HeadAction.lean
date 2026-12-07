import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Affine actions of positive digit lists on a free tail. -/
noncomputable section

namespace Landfall.ChangeEvaluation

def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem weight_pos (n : ℕ) : 0 < weight n := pow_pos (by norm_num) _

theorem weight_add (i j : ℕ) : weight (i + j) = weight i * weight j := pow_add _ _ _

theorem weight_succ (n : ℕ) : weight (n + 1) = weight n / 2 := by
  rw [weight_add]; simp [weight, div_eq_mul_inv]

def sign (reversed : Bool) : ℝ := if reversed then -1 else 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

@[ext] structure Action where
  origin : ℝ
  duration : ℕ
  reversed : Bool

def Action.apply (P : Action) (t : ℝ) : ℝ :=
  P.origin + sign P.reversed * weight P.duration * t

def Action.compose (outer inner : Action) : Action :=
  ⟨outer.apply inner.origin, outer.duration + inner.duration, outer.reversed ^^ inner.reversed⟩

def identity : Action := ⟨0, 0, false⟩

def digit (a : ℕ+) : Action := ⟨2 * weight a, a, true⟩

theorem apply_compose (P R : Action) (t : ℝ) :
    (P.compose R).apply t = P.apply (R.apply t) := by
  simp only [Action.apply, Action.compose, weight_add, sign_xor]
  ring

theorem compose_assoc (P R U : Action) : (P.compose R).compose U = P.compose (R.compose U) := by
  apply Action.ext
  · exact apply_compose P R U.origin
  · exact Nat.add_assoc ..
  · exact Bool.xor_assoc ..

private theorem id_compose (P : Action) : identity.compose P = P := by
  cases P
  simp [Action.compose, Action.apply, identity, weight, sign]

def ofDigits : List ℕ+ → Action
  | [] => identity
  | a :: ds => (digit a).compose (ofDigits ds)

theorem ofDigits_append (ds es : List ℕ+) :
    ofDigits (ds ++ es) = (ofDigits ds).compose (ofDigits es) := by
  induction ds with
  | nil => exact (id_compose _).symm
  | cons a ds ih => rw [List.cons_append, ofDigits, ih, ← compose_assoc]; rfl

/-- Two legitimate tail queries (the empty list and digit 2) identify the entire operation. -/
theorem two_tests (P R : Action) :
    P = R ↔ P.apply 0 = R.apply 0 ∧ P.apply (1/2) = R.apply (1/2) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h2⟩
    simp only [Action.apply, mul_zero, add_zero] at h0
    have scale : sign P.reversed * weight P.duration = sign R.reversed * weight R.duration := by
      simp only [Action.apply] at h2
      linarith
    have p := weight_pos P.duration
    have r := weight_pos R.duration
    have dir : P.reversed = R.reversed := by
      cases a : P.reversed <;> cases b : R.reversed <;> simp_all [sign] <;> linarith
    apply Action.ext h0 _ dir
    apply pow_right_injective₀ (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)
    rw [dir] at scale
    exact mul_left_cancel₀ (by cases h : R.reversed <;> simp [sign]) scale

end Landfall.ChangeEvaluation
