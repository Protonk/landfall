import Arithmetic.Continuation.CompleteRecord

namespace CompleteRecordClient
open Landfall.CircuitInterface Landfall.CompleteRecord

/-- Run the table with the same stopped integer and each possible paid bit. -/
theorem lookup_at_three :
    let value (x : Fin 2 → Bool) := (scaled false (List.ofFn x)).val
    let parity (x : Fin 2 → Bool) (_ : Fin 1) := decide ((digits (List.ofFn x)).length % 2 = 1)
    let read := lookup value parity
    (read (4, fun _ => true) true 2, read (4, fun _ => false) true 2) = (false, true) := by
  decide +kernel

/-- At sum three the earlier integer reduces the required message from two bits to one. -/
theorem cost_at_three (b : ℕ) :
    (∃ (send : (Fin 2 → Bool) → (Fin b → Bool))
       (read : ℕ → (Fin b → Bool) → Bool → BitVec (indexWidth 2) → Bool),
      ∀ x e j, read (scaled false (List.ofFn x)).val (send x) e j = answer x e j) ↔ 1 ≤ b :=
  stopped_cost 2 b

end CompleteRecordClient
