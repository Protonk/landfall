import Arithmetic.Continuation.Frame
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-! The bits of a completed head are parities of prefixes of its gap mask.
As in `CircuitInterface`, `n` counts gaps and the public digit sum is `n + 1`. -/

namespace Landfall.PrefixParity

open CircuitInterface

/-- XOR the first k gaps, starting at the left end of the row. -/
def prefixXor (xs : List Bool) (k : ℕ) : Bool := (xs.take k).foldr Bool.xor false

private theorem stage_bound (e : Bool) (xs : List Bool) :
    (scaled e xs).val < 2 ^ (xs.length + 3) :=
  (Nat.le_of_lt_succ (scaled e xs).isLt).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem empty_mod_eight (xs : List Bool) : (scaled false xs).val % 8 = 4 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => exact ih
    | true =>
      change (2 ^ (xs.length + 3) - (scaled false xs).val) % 8 = 4
      have bound := stage_bound false xs
      have multiple : 2 ^ (xs.length + 3) = 2 ^ xs.length * 8 := by rw [pow_add]; rfl
      omega

theorem selectors_adjacent (xs : List Bool) :
    (scaled true xs).val + 1 = (scaled false xs).val ∨
    (scaled false xs).val + 1 = (scaled true xs).val := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons b xs ih =>
    cases b with
    | false => exact ih
    | true =>
      have ht := stage_bound true xs
      have hf := stage_bound false xs
      simp only [scaled, reduceIte]
      omega

private theorem probe_odd (xs : List Bool) : (scaled true xs).val % 2 = 1 := by
  have residue := empty_mod_eight xs
  have adjacent := selectors_adjacent xs
  omega

/-- In a positive bit position an odd value is complemented precisely below
the exponent of the reflecting power of two. At and above that exponent it is zero. -/
theorem reflected_bit {v r j : ℕ} (odd : v % 2 = 1) (hv : v < 2 ^ r) (hj : 0 < j) :
    (2 ^ r - v).testBit j = (decide (j < r) && !v.testBit j) := by
  have pred : v - 1 + 1 = v := by omega
  have keep : (v - 1).testBit j = v.testBit j := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Nat.testBit_succ, Nat.testBit_succ, show (v - 1) / 2 = v / 2 by omega]
  simpa only [pred, keep] using
    (Nat.testBit_two_pow_sub_succ (x := v - 1) (n := r) (by omega) j)

private theorem step_bit (b : Bool) (xs : List Bool) (j : ℕ) (hj : 0 < j) :
    (scaled true (b :: xs)).val.testBit j =
      ((b && decide (j < xs.length + 3)) ^^ (scaled true xs).val.testBit j) := by
  cases b with
  | false => simp [scaled]
  | true =>
    change (2 ^ (xs.length + 3) - (scaled true xs).val).testBit j = _
    rw [reflected_bit (probe_odd xs) (stage_bound true xs) hj]
    by_cases active : j < xs.length + 3
    · simp [active]
    · have high := Nat.testBit_lt_two_pow ((stage_bound true xs).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : xs.length + 3 ≤ j)))
      simp [active, high]

private theorem probe_high (xs : List Bool) (j : ℕ) (hj : 2 ≤ j) :
    (scaled true xs).val.testBit j = prefixXor xs (xs.length + 2 - j) := by
  induction xs with
  | nil =>
    simp only [prefixXor, List.take_nil, List.foldr_nil]
    change (3 : ℕ).testBit j = false
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) hj))
  | cons b xs ih =>
    rw [step_bit b xs j (by omega), ih]
    by_cases active : j < xs.length + 3
    · have len : (b :: xs).length + 2 - j = (xs.length + 2 - j) + 1 := by simp; omega
      rw [len]
      simp [active, prefixXor]
    · have len : (b :: xs).length + 2 - j = 0 := by simp; omega
      rw [len]
      simp [active, prefixXor, show xs.length + 2 - j = 0 by omega]

private theorem probe_one (xs : List Bool) :
    (scaled true xs).val.testBit 1 = !prefixXor xs xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [step_bit b xs 1 (by decide), ih]
    simp [prefixXor]

private theorem empty_low (xs : List Bool) (j : ℕ) (hj : j < 3) :
    (scaled false xs).val.testBit j = (4 : ℕ).testBit j := by
  have h := congrArg (fun v : ℕ => v.testBit j) (empty_mod_eight xs)
  change ((scaled false xs).val % 2 ^ 3).testBit j = _ at h
  rw [Nat.testBit_mod_two_pow] at h
  simpa only [hj, decide_true, Bool.true_and] using h

private theorem common_high (xs : List Bool) (i : ℕ) :
    (scaled false xs).val.testBit (i + 3) = (scaled true xs).val.testBit (i + 3) := by
  have residue := empty_mod_eight xs
  have adjacent := selectors_adjacent xs
  have eq : (scaled false xs).val / 8 = (scaled true xs).val / 8 := by omega
  exact (Nat.testBit_div_two_pow _ i (n := 3)).symm.trans
    ((congrArg (fun v : ℕ => v.testBit i) eq).trans (Nat.testBit_div_two_pow _ i (n := 3)))

/-- The digit-2 probe reads the parity of a left prefix. Truncated subtraction
also gives the empty prefix at every padded index. -/
theorem answer_true_prefix {n : ℕ} (x : Fin n → Bool) (j : BitVec (indexWidth n))
    (hj : 2 ≤ j.toNat) :
    answer x true j = prefixXor (List.ofFn x) (n + 2 - j.toNat) := by
  simpa only [answer, List.length_ofFn] using probe_high (List.ofFn x) j.toNat hj

/-- The single fixed query used in the fan-in lower bounds. -/
theorem answer_bit_two {n : ℕ} (x : Fin n → Bool) :
    answer x true 2 = prefixXor (List.ofFn x) n := by
  have fits : 2 < 2 ^ indexWidth n :=
    lt_of_le_of_lt (by omega : 2 ≤ n + 2) Nat.lt_log2_self
  have index : (2 : BitVec (indexWidth n)).toNat = 2 := Nat.mod_eq_of_lt fits
  rw [answer_true_prefix x 2 (by omega), index, Nat.add_sub_cancel]

/-- All bits on the actual selector and unsigned binary index wires. -/
theorem answer_bits {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n)) :
    answer x e j = match j.toNat with
      | 0 => e
      | 1 => e && !prefixXor (List.ofFn x) n
      | 2 => !e || prefixXor (List.ofFn x) n
      | i + 3 => prefixXor (List.ofFn x) (n + 2 - (i + 3)) := by
  unfold answer
  generalize j.toNat = k
  cases k with
  | zero =>
    cases e
    · exact empty_low _ 0 (by decide)
    · exact Nat.mod_two_eq_one_iff_testBit_zero.mp (probe_odd _)
  | succ k =>
    cases k with
    | zero =>
      cases e
      · exact empty_low _ 1 (by decide)
      · simpa using probe_one (List.ofFn x)
    | succ k =>
      cases k with
      | zero =>
        cases e
        · exact empty_low _ 2 (by decide)
        · simpa using probe_high (List.ofFn x) 2 (by decide)
      | succ i =>
        have h := probe_high (List.ofFn x) (i + 3) (by omega)
        cases e
        · rw [common_high]; simpa using h
        · simpa using h

/-- The prefix ending at zero-based gap i is probed at j = S - i. -/
def queryAtGap {n : ℕ} (i : Fin n) : BitVec (indexWidth n) :=
  BitVec.ofNatLT (n + 1 - i.val)
    (lt_of_le_of_lt (by omega : n + 1 - i.val ≤ n + 2) Nat.lt_log2_self)

private theorem prefix_succ (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    prefixXor xs (i + 1) = (prefixXor xs i ^^ xs[i]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => simp [prefixXor]
    | succ i =>
      have bound : i < xs.length := by simpa using hi
      change (b ^^ prefixXor xs (i + 1)) = ((b ^^ prefixXor xs i) ^^ xs[i])
      rw [ih i bound, Bool.xor_assoc]

theorem first_gap_separates {n : ℕ} {x y : Fin n → Bool} (i : Fin n)
    (before : ∀ k < i, x k = y k) (diff : x i ≠ y i) :
    answer x true (queryAtGap i) ≠ answer y true (queryAtGap i) := by
  have hi := i.isLt
  have initial : (List.ofFn x).take i.val = (List.ofFn y).take i.val := by
    apply List.ext_getElem
    · simp
    · intro k hk _
      have early : k < i.val := by simpa [Nat.min_eq_left hi.le] using hk
      simpa using before ⟨k, by omega⟩ early
  have equalParity : prefixXor (List.ofFn x) i.val = prefixXor (List.ofFn y) i.val :=
    congrArg (List.foldr Bool.xor false) initial
  have valid : 2 ≤ (queryAtGap i).toNat := by change 2 ≤ n + 1 - i.val; omega
  have count : n + 2 - (queryAtGap i).toNat = i.val + 1 := by
    change n + 2 - (n + 1 - i.val) = i.val + 1
    omega
  rw [answer_true_prefix x _ valid, answer_true_prefix y _ valid, count,
    prefix_succ _ _ (by simp), prefix_succ _ _ (by simp), equalParity]
  simpa only [List.getElem_ofFn, ne_eq, Bool.xor_right_inj] using diff

/-- Locate the first unequal gap of two distinct, equally framed heads. -/
def firstDifferingGap {n : ℕ} (x y : Fin n → Bool) (hne : x ≠ y) : Fin n :=
  Fin.find (fun i => x i ≠ y i) (Function.ne_iff.mp hne)

theorem first_differing_gap_separates {n : ℕ} {x y : Fin n → Bool} (hne : x ≠ y) :
    let j := queryAtGap (firstDifferingGap x y hne)
    answer x true j ≠ answer y true j := by
  apply first_gap_separates
  · intro k earlier
    exact not_not.mp (Fin.find_min (Function.ne_iff.mp hne) earlier)
  · exact Fin.find_spec (Function.ne_iff.mp hne)

/-- One common index, on one digit-2 play, separates any distinct masks. -/
theorem exists_gap_query {n : ℕ} {x y : Fin n → Bool} (hne : x ≠ y) :
    ∃ i : Fin n, answer x true (queryAtGap i) ≠ answer y true (queryAtGap i) := by
  exact ⟨firstDifferingGap x y hne, first_differing_gap_separates hne⟩

/-- With digit 2 public, the receiver takes just a b-bit record and a late index. -/
theorem fixed_handoff_iff (n b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool))
       (read : (Fin b → Bool) → BitVec (indexWidth n) → Bool),
       ∀ x j, read (send x) j = answer x true j) ↔ n ≤ b := by
  constructor
  · rintro ⟨send, read, correct⟩
    have injective : Function.Injective send := by
      intro x y merge
      by_contra different
      obtain ⟨i, sep⟩ := exists_gap_query different
      exact sep (by rw [← correct x, merge, correct])
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa using Fintype.card_le_of_injective send injective
  · intro fits
    refine ⟨fun x i => if h : i.val < n then x ⟨i.val, h⟩ else false,
      fun record j => answer (fun i : Fin n => record (i.castLE fits)) true j, ?_⟩
    intro x j
    simp

end Landfall.PrefixParity
