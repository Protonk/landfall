import Arithmetic.Continuation.FirstGap
import Mathlib.Data.List.OfFn

/-! Alice's message is priced after Dido receives an observation of the same
completed head. With public digit sum `n + 1`, both the continuation and the
unsigned bit index arrive after the message. -/

namespace Landfall.CompleteRecord
open Landfall.CircuitInterface

variable {n b : ℕ} {Held : Type} [DecidableEq Held]
  (held : (Fin n → Bool) → Held) (send : (Fin n → Bool) → (Fin b → Bool))

/-- A finite public table. A row is true if the question has a yes witness
among the masks with exactly the received record. Unattained rows read false. -/
def lookup (record : Held × (Fin b → Bool)) (e : Bool) (j : BitVec (indexWidth n)) : Bool :=
  decide (∃ x, (held x, send x) = record ∧ answer x e j = true)

/-- At the public sum n+1 every mask is legal. Both continuations and all
represented indices are available after Dido receives the fixed-width message. -/
theorem decoder_iff_same_answers :
    (∃ read : Held × (Fin b → Bool) → Bool → BitVec (indexWidth n) → Bool,
      ∀ x e j, read (held x, send x) e j = answer x e j) ↔
    ∀ x y, (held x, send x) = (held y, send y) →
      ∀ e j, answer x e j = answer y e j := by
  constructor
  · rintro ⟨read, correct⟩ x y same e j
    rw [← correct x, ← correct y, same]
  · intro agree
    refine ⟨lookup held send, fun x e j => ?_⟩
    unfold lookup
    cases hx : answer x e j with
    | true => exact decide_eq_true ⟨x, rfl, hx⟩
    | false =>
      apply decide_eq_false_iff_not.mpr
      rintro ⟨y, same, yes⟩
      rw [agree y x same e j, hx] at yes
      contradiction

/-- In the public frame the exact stopped integer and all of its legal bit
answers determine one another, including when the index has padded encodings. -/
theorem stopped_eq_iff_word_eq {n : ℕ} (x y : Fin n → Bool) :
    (scaled false (List.ofFn x)).val = (scaled false (List.ofFn y)).val ↔
      answer x false = answer y false := by
  constructor
  · intro same
    funext j
    simp only [answer, same]
  · intro same
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases fits : k < 2 ^ indexWidth n
    · simpa [answer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] using
        congrFun same (BitVec.ofNat (indexWidth n) k)
    · have room : n + 2 < 2 ^ indexWidth n := Nat.lt_log2_self
      rw [high_bit x false (by omega : n + 3 ≤ k), high_bit y false (by omega : n + 3 ≤ k)]

/-- The cutter toggles once per completed division, starting at even. -/
def oddDivisions (xs : List Bool) : Bool := decide ((digits xs).length % 2 = 1)

private theorem odd_cons (b : Bool) (xs : List Bool) :
    oddDivisions (b :: xs) = if b then !oddDivisions xs else oddDivisions xs := by
  cases b with
  | false => rfl
  | true =>
    simp only [oddDivisions, digits, blocks, ↓reduceIte, List.length_cons]
    by_cases odd : ((blocks xs).2.length + 1) % 2 = 1
    · simp [odd, show ((blocks xs).2.length + 1 + 1) % 2 ≠ 1 by omega]
    · simp [odd, show ((blocks xs).2.length + 1 + 1) % 2 = 1 by omega]

private theorem appended_offset (xs : List Bool) :
    if oddDivisions xs then (scaled true xs).val + 1 = (scaled false xs).val
    else (scaled true xs).val = (scaled false xs).val + 1 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    have stoppedBound := (scaled false xs).isLt
    have appendedBound := (scaled true xs).isLt
    have grow : 2 ^ (xs.length + 2) ≤ 2 ^ (xs.length + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    cases b <;> cases odd : oddDivisions xs <;> simp [scaled, odd_cons, odd] at * <;> omega

/-- Read either selector from the earlier integer, the final parity and the
late bit index. There is no head argument. -/
def readStopped {n : ℕ} (stopped : ℕ) (odd selector : Bool) (j : BitVec (indexWidth n)) : Bool :=
  (if selector then (if odd then stopped - 1 else stopped + 1) else stopped).testBit j.toNat

theorem read_stopped_correct {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n)) :
    readStopped (n := n) (scaled false (List.ofFn x)).val (oddDivisions (List.ofFn x)) e j =
      answer x e j := by
  cases e with
  | false => rfl
  | true =>
    have offset := appended_offset (List.ofFn x)
    unfold readStopped answer
    congr 1
    cases h : oddDivisions (List.ofFn x) <;> simp [h] at * <;> omega

private theorem stopped_last_gap (n : ℕ) (last : Bool) :
    (scaled false (List.ofFn (Fin.snoc (fun _ : Fin n => false) last))).val = 4 := by
  have mask : List.ofFn (Fin.snoc (fun _ : Fin n => false) last (α := fun _ => Bool)) =
      List.replicate n false ++ [last] := by
    rw [List.ofFn_succ']
    simp [List.ofFn_const]
  rw [mask]
  clear mask
  induction n with
  | zero => cases last <;> rfl
  | succ n ih => simpa [List.replicate_succ, scaled] using ih

/-- Given the exact stopped integer, zero bits suffice at sum one, and one
additional bit is necessary and sufficient at every larger public sum. -/
theorem stopped_cost (n b : ℕ) :
    (∃ (send : (Fin n → Bool) → (Fin b → Bool))
       (read : ℕ → (Fin b → Bool) → Bool → BitVec (indexWidth n) → Bool),
      ∀ x e j, read (scaled false (List.ofFn x)).val (send x) e j = answer x e j) ↔
    min n 1 ≤ b := by
  constructor
  · rintro ⟨send, read, correct⟩
    cases n with
    | zero => simp
    | succ n =>
      by_contra small
      have zero : b = 0 := by omega
      subst b
      let left := Fin.snoc (fun _ : Fin n => false) false (α := fun _ => Bool)
      let right := Fin.snoc (fun _ : Fin n => false) true (α := fun _ => Bool)
      have distinct : left ≠ right := by
        intro eq
        simpa [left, right] using congrFun eq (Fin.last n)
      obtain ⟨i, separates⟩ := PrefixParity.exists_gap_query distinct
      apply separates
      rw [← correct left, ← correct right, Subsingleton.elim (send left) (send right)]
      rw [show (scaled false (List.ofFn left)).val = 4 from stopped_last_gap n false,
          show (scaled false (List.ofFn right)).val = 4 from stopped_last_gap n true]
  · intro fits
    cases b with
    | zero =>
      have zero : n = 0 := by omega
      subst n
      exact ⟨fun _ i => i.elim0, fun k _ => readStopped (n := 0) k true,
        fun x e j => by simpa [oddDivisions, digits, blocks] using read_stopped_correct x e j⟩
    | succ b =>
      exact ⟨fun x _ => oddDivisions (List.ofFn x), fun k msg => readStopped (n := n) k (msg 0),
        fun x e j => read_stopped_correct x e j⟩

end Landfall.CompleteRecord
