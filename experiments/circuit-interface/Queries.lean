import Arithmetic.CircuitInterface

/-! Emit the actual Boolean outputs for the independent gate and rational check.
The printed mask has its leftmost gap most significant. Bit j of the last
column is the answer to binary index j, including every unused encoding. -/

open Landfall.CircuitInterface

def main : IO Unit := do
  for n in [:8] do
    for mask in [:2 ^ n] do
      let x : Fin n → Bool := fun i => mask.testBit (n - 1 - i.val)
      for e in [false, true] do
        let mut row := 0
        for j in [:2 ^ indexWidth n] do
          if answer x e (BitVec.ofNat _ j) then
            row := row + 2 ^ j
        IO.println s!"{n + 1} {mask} {e.toNat} {row}"
