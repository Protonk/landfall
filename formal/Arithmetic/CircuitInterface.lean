import Arithmetic.ChangeEvaluation

/-! One cut bit per gap of a completed head. The selector and the binary index
arrive after the mask. In this file `n` counts gaps, so the public digit sum is
`S = n + 1`, including the zero-gap case. -/

namespace Landfall.CircuitInterface

open ChangeEvaluation

/-- Decode the nonempty row as its first block and remaining blocks. List order
is physical order, starting at the leftmost gap. -/
def blocks : List Bool → ℕ+ × List ℕ+
  | [] => (1, [])
  | b :: xs =>
    let rest := blocks xs
    if b then (1, rest.1 :: rest.2) else (rest.1 + 1, rest.2)

def digits (xs : List Bool) : List ℕ+ := (blocks xs).1 :: (blocks xs).2

/-- Emit the internal gaps of a nonempty list of positive block lengths. -/
def cuts (a : ℕ+) : List ℕ+ → List Bool
  | [] => List.replicate a.natPred false
  | b :: ds => List.replicate a.natPred false ++ true :: cuts b ds

private theorem cuts_succ (a : ℕ+) (ds : List ℕ+) :
    cuts (a + 1) ds = false :: cuts a ds := by
  have h : (a + 1).natPred = a.natPred + 1 := by
    rw [a.natPred_add_one]
    rfl
  cases ds <;> simp only [cuts, h, List.replicate_succ, List.cons_append]

theorem cuts_blocks (xs : List Bool) : cuts (blocks xs).1 (blocks xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [blocks, cuts_succ, cuts, ih, PNat.natPred]

theorem blocks_cuts (a : ℕ+) (ds : List ℕ+) : blocks (cuts a ds) = (a, ds) := by
  induction ds generalizing a with
  | nil =>
    induction a using PNat.recOn with
    | one => rfl
    | succ a ih => rw [cuts_succ]; simp [blocks, ih]
  | cons b ds tail =>
    induction a using PNat.recOn with
    | one => change blocks (true :: cuts b ds) = _; simp [blocks, tail]
    | succ a ih => rw [cuts_succ]; simp [blocks, ih]

theorem digit_sum (xs : List Bool) : ((digits xs).map PNat.val).sum = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [digits, blocks, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

private theorem digits_injective : Function.Injective digits := by
  intro xs ys eq
  obtain ⟨head, tail⟩ := List.cons.inj eq
  rw [← cuts_blocks xs, head, tail, cuts_blocks]

/-- With one position the scaled answers are 4 and 3. Prepending a gap
doubles the public scale. A cut reflects the old integer in the new scale. -/
def scaled (e : Bool) : (xs : List Bool) → Fin (2 ^ (xs.length + 2) + 1)
  | [] => ⟨if e then 3 else 4, by cases e <;> decide⟩
  | b :: xs =>
    let v := scaled e xs
    ⟨if b then 2 ^ (xs.length + 3) - v.val else v.val, by
      have bound := v.isLt
      change _ < 2 ^ (xs.length + 3) + 1
      have grow : 2 ^ (xs.length + 2) ≤ 2 ^ (xs.length + 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      cases b <;> simp only [Bool.false_eq_true, reduceIte] <;> omega⟩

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

/-- The index has just enough binary wires to name positions 0 through n+2. -/
def indexWidth (n : ℕ) : ℕ := (n + 2).log2 + 1

/-- `x 0` is the leftmost gap. Index wires have ordinary unsigned binary value.
Natural testBit reads from the least significant end, zero above the word. -/
def answer {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n)) : Bool :=
  (scaled e (List.ofFn x)).val.testBit j.toNat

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

/-- All information available to the second party before the late query is
in the `b` binary coordinates of `send x`. -/
structure Handoff (n b : ℕ) where
  send : (Fin n → Bool) → (Fin b → Bool)
  read : (Fin b → Bool) → Bool → BitVec (indexWidth n) → Bool

def Handoff.Correct {n b : ℕ} (p : Handoff n b) : Prop :=
  ∀ x e j, p.read (p.send x) e j = answer x e j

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

/-- Copy each gap to its own public slot as it arrives. -/
def keepMask (n : ℕ) : Handoff n n := ⟨id, answer⟩

theorem keepMask_correct (n : ℕ) : (keepMask n).Correct := by intro x e j; rfl

theorem two_position_controls :
    (scaled false [false]).val = 4 ∧ (scaled false [true]).val = 4 ∧
    (scaled true [false]).val = 3 ∧ (scaled true [true]).val = 5 ∧
    answer (n := 1) (fun _ => false) true 2 = false ∧
    answer (n := 1) (fun _ => true) true 2 = true := by decide

end Landfall.CircuitInterface
