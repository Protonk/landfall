import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-! One cut bit per gap of a completed head. The selector and the binary index
arrive after the mask. In this file `n` counts gaps, so the public digit sum is
`S = n + 1`, including the zero-gap case. -/

namespace Landfall.CircuitInterface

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

/-- The index has just enough binary wires to name positions 0 through n+2. -/
def indexWidth (n : ℕ) : ℕ := (n + 2).log2 + 1

/-- `x 0` is the leftmost gap. Index wires have ordinary unsigned binary value.
Natural testBit reads from the least significant end, zero above the word. -/
def answer {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n)) : Bool :=
  (scaled e (List.ofFn x)).val.testBit j.toNat

theorem scaled_le {n : ℕ} (x : Fin n → Bool) (e : Bool) :
    (scaled e (List.ofFn x)).val ≤ 2 ^ (n + 2) := by
  simpa only [List.length_ofFn] using Nat.le_of_lt_succ (scaled e (List.ofFn x)).isLt

theorem high_bit {n i : ℕ} (x : Fin n → Bool) (e : Bool) (hi : n + 3 ≤ i) :
    (scaled e (List.ofFn x)).val.testBit i = false :=
  Nat.testBit_lt_two_pow ((scaled_le x e).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem unused_index {n : ℕ} (x : Fin n → Bool) (e : Bool) (j : BitVec (indexWidth n))
    (hj : n + 3 ≤ j.toNat) : answer x e j = false := high_bit x e hj

/-- All information available to the second party before the late query is
in the `b` binary coordinates of `send x`. -/
structure Handoff (n b : ℕ) where
  send : (Fin n → Bool) → (Fin b → Bool)
  read : (Fin b → Bool) → Bool → BitVec (indexWidth n) → Bool

def Handoff.Correct {n b : ℕ} (p : Handoff n b) : Prop :=
  ∀ x e j, p.read (p.send x) e j = answer x e j

/-- Copy each gap to its own public slot as it arrives. -/
def keepMask (n : ℕ) : Handoff n n := ⟨id, answer⟩

theorem keepMask_correct (n : ℕ) : (keepMask n).Correct := by intro x e j; rfl

end Landfall.CircuitInterface
