import Arithmetic.CircuitInterface
import Arithmetic.Continuation.FirstGap

namespace Landfall.PrefixParity

open CircuitInterface

theorem orientation_three :
    (scaled true [false, true]).val = 5 ∧ (scaled true [true, false]).val = 13 ∧
    answer ![false, true] true 2 = true ∧ answer ![true, false] true 2 = true ∧
    answer ![false, true] true 3 = false ∧ answer ![true, false] true 3 = true := by decide

end Landfall.PrefixParity
