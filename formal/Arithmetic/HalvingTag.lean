namespace Landfall.MovePassage

inductive Tag | G | H deriving DecidableEq, Repr

def Tag.moves : Tag → Nat | .G => 1 | .H => 2

end Landfall.MovePassage
