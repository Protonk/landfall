import RootCut

open Landfall RootCut

#print axioms accepted_remainders
#print axioms reachable
#print axioms root_step
#print axioms one_digit
#print axioms flag_thresholds
#print axioms one_price
#print axioms stop_price
#print axioms early_price
#print axioms verdict_only_price
#print axioms zero_root
#print axioms early_zero
#print axioms resume_correct
#print axioms common_zeros
#print axioms suffix_price
#print axioms two_digit_price
#print axioms two_digit_collision
#print axioms SquareCarry.all_suffixes
#print axioms SquareCarry.early_exact
#print axioms SquareCarry.late_iff
#print axioms SquareCarry.late_with_last_bit
#print axioms and_early
#print axioms and_late
#print axioms and_replay

private def replayAND (_state : Fin 3) (carry last : Bool) := (carry && last).toNat

def main : IO Unit := do
  for u in [false,true] do
    for v in [false,true] do
      let word := Reader.word u v
      let carry := SquareCarry.wordCarry u v
      let state := SquareCarry.terminal u v
      let early := SquareCarry.earlyScore (SquareCarry.lookup fun x y => (x && y).toNat)
        SquareCarry.wordCarry u v
      let replay := replayAND state carry (word.getLastD false)
      let expected := (u && v).toNat
      unless carry == u && state.val == 0 && early == expected && replay == expected do
        throw (IO.userError "square-carry control failed")
      let bits := String.ofList (word.map fun b => if b then '1' else '0')
      IO.println s!"{bits}  early AND={early}  late pins=({state.val},{carry.toNat})  replay AND={replay}"
