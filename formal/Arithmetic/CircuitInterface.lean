import Arithmetic.ChangeEvaluation
import Arithmetic.Continuation.Frame

/-! One cut bit per gap of a completed head. The selector and the binary index
arrive after the mask. In this file `n` counts gaps, so the public digit sum is
`S = n + 1`, including the zero-gap case. -/

namespace Landfall.CircuitInterface

open ChangeEvaluation

private theorem digits_injective : Function.Injective digits := by
  intro xs ys eq
  obtain ⟨head, tail⟩ := List.cons.inj eq
  rw [← cuts_blocks xs, head, tail, cuts_blocks]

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

private theorem scaled_le {n : ℕ} (x : Fin n → Bool) (e : Bool) :
    (scaled e (List.ofFn x)).val ≤ 2 ^ (n + 2) := by
  simpa only [List.length_ofFn] using Nat.le_of_lt_succ (scaled e (List.ofFn x)).isLt

/-- The stated real quantity has a bounded natural witness whose selected bit
is the output on the actual input wires. -/
theorem answer_spec {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n)) :
    ∃ k : ℕ, k ≤ 2 ^ (n + 2) ∧
      (k : ℝ) = 2 ^ (n + 2) * (ofDigits (digits (List.ofFn x))).apply (e.toNat / 2) ∧
      answer x e j = k.testBit j.toNat := by
  exact ⟨_, scaled_le x e, by simpa only [List.length_ofFn] using scaled_eq e (List.ofFn x), rfl⟩

private theorem high_bit {n i : ℕ} (x : Fin n → Bool) (e : Bool) (hi : n + 3 ≤ i) :
    (scaled e (List.ofFn x)).val.testBit i = false :=
  Nat.testBit_lt_two_pow ((scaled_le x e).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem unused_index {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n))
    (hj : n + 3 ≤ j.toNat) : answer x e j = false := high_bit x e hj

/-- Each pair of distinct masks disagrees on a legal, binary-encoded one-bit query. -/
theorem exists_query {n : ℕ} {x y : Fin n → Bool} (hne : x ≠ y) :
    ∃ e j, j.toNat < n + 3 ∧ answer x e j ≠ answer y e j := by
  by_contra! agree
  have same (e : Bool) : (scaled e (List.ofFn x)).val = (scaled e (List.ofFn y)).val := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n + 3
    · have fits : i < 2 ^ indexWidth n :=
        lt_of_le_of_lt (by omega : i ≤ n + 2) Nat.lt_log2_self
      exact agree e (BitVec.ofNatLT i fits) hi
    · rw [high_bit x e (by omega), high_bit y e (by omega)]
  have probe (e : Bool) :
      (ofDigits (digits (List.ofFn x))).apply (e.toNat / 2) =
      (ofDigits (digits (List.ofFn y))).apply (e.toNat / 2) := by
    have eq := congrArg (Nat.cast : ℕ → ℝ) (same e)
    simp only [scaled_eq, List.length_ofFn] at eq
    exact mul_left_cancel₀ (by positivity) eq
  apply hne
  apply List.ofFn_injective
  apply digits_injective
  apply ofDigits_injective
  exact (two_tests _ _).2 ⟨by simpa using probe false, by simpa using probe true⟩
theorem record_injective {n b : ℕ} (p : Handoff n b) (h : p.Correct) :
    Function.Injective p.send := by
  intro x y merge
  by_contra different
  obtain ⟨e, j, _, sep⟩ := exists_query different
  exact sep (by rw [← h x e j, merge, h])

theorem handoff_lower {n b : ℕ} (p : Handoff n b) (h : p.Correct) : n ≤ b := by
  have card := Fintype.card_le_of_injective p.send (record_injective p h)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa using card

theorem two_position_controls :
    (scaled false [false]).val = 4 ∧ (scaled false [true]).val = 4 ∧
    (scaled true [false]).val = 3 ∧ (scaled true [true]).val = 5 ∧
    answer (n := 1) (fun _ => false) true 2 = false ∧
    answer (n := 1) (fun _ => true) true 2 = true := by decide

end Landfall.CircuitInterface
