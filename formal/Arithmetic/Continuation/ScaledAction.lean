import Arithmetic.Continuation.Frame
import Arithmetic.Continuation.HeadAction

namespace Landfall.CircuitInterface

open ChangeEvaluation

private theorem digit_apply (a : ℕ+) (ds : List ℕ+) (t : ℝ) :
    (ofDigits (a :: ds)).apply t = weight a * (2 - (ofDigits ds).apply t) := by
  rw [ofDigits, apply_compose]
  simp [digit, Action.apply, sign]
  ring

private theorem no_cut (xs : List Bool) (t : ℝ) :
    (ofDigits (digits (false :: xs))).apply t = (ofDigits (digits xs)).apply t / 2 := by
  simp only [digits, blocks, Bool.false_eq_true, reduceIte, digit_apply, PNat.add_coe,
    PNat.val_ofNat, weight, pow_succ]
  ring

private theorem cut (xs : List Bool) (t : ℝ) :
    (ofDigits (digits (true :: xs))).apply t = 1 - (ofDigits (digits xs)).apply t / 2 := by
  change (ofDigits (1 :: digits xs)).apply t = _
  rw [digit_apply]
  norm_num [weight]
  ring

/-- The integer evaluator implements both real continuation probes exactly. -/
theorem scaled_eq (e : Bool) (xs : List Bool) :
    ((scaled e xs).val : ℝ) =
      2 ^ (xs.length + 2) * (ofDigits (digits xs)).apply (e.toNat / 2) := by
  induction xs with
  | nil =>
    cases e <;> norm_num [scaled, digits, blocks, ofDigits, digit, Action.compose,
      Action.apply, identity, sign, weight]
  | cons b xs ih =>
    have bound : (scaled e xs).val ≤ 2 ^ (xs.length + 3) :=
      (Nat.le_of_lt_succ (scaled e xs).isLt).trans (Nat.pow_le_pow_right (by decide) (by omega))
    cases b with
    | false =>
      rw [no_cut]
      change ((scaled e xs).val : ℝ) = 2 ^ (xs.length + 3) * _
      rw [ih, pow_succ]
      ring
    | true =>
      rw [cut]
      change ((2 ^ (xs.length + 3) - (scaled e xs).val : ℕ) : ℝ) = 2 ^ (xs.length + 3) * _
      rw [Nat.cast_sub bound, Nat.cast_pow, ih]
      norm_num
      rw [pow_succ (2 : ℝ) (xs.length + 2)]
      ring

/-- The stated real quantity has a bounded natural witness whose selected bit
is the output on the actual input wires. -/
theorem answer_spec {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n)) :
    ∃ k : ℕ, k ≤ 2 ^ (n + 2) ∧
      (k : ℝ) = 2 ^ (n + 2) * (ofDigits (digits (List.ofFn x))).apply (e.toNat / 2) ∧
      answer x e j = k.testBit j.toNat := by
  exact ⟨_, scaled_le x e, by simpa only [List.length_ofFn] using scaled_eq e (List.ofFn x), rfl⟩

end Landfall.CircuitInterface
