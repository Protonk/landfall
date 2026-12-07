import Arithmetic.CarryClock
import Arithmetic.HalvingTag

namespace Landfall.MovePassage

open CarryClock

local notation "m" => (3 / 2 : ℝ)
local notation "X" => orbit m

/-- Move `n` halves and opens the interval at arrival `n+1`. The tag describes
all subsequent moves through the next halving. These indices belong to the proof. -/
def HalvingGap (n : ℕ) (tag : Tag) : Prop :=
  carry m (X n) = 1 ∧ match tag with
    | .G => carry m (X (n + 1)) = 1
    | .H => carry m (X (n + 1)) = 0 ∧ carry m (X (n + 2)) = 1

end Landfall.MovePassage
