import Arithmetic.Continuation.Frame

namespace CompleteRecord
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

/-- Run the table with the same stopped integer and each possible paid bit. -/
theorem lookup_at_three :
    let value (x : Fin 2 → Bool) := (scaled false (List.ofFn x)).val
    let parity (x : Fin 2 → Bool) (_ : Fin 1) := decide ((digits (List.ofFn x)).length % 2 = 1)
    let read := lookup value parity
    (read (4, fun _ => true) true 2, read (4, fun _ => false) true 2) = (false, true) := by
  decide +kernel

end CompleteRecord
