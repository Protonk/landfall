import Arithmetic.Continuation.FirstGap

namespace Landfall.CircuitInterface

/-- With public digit sum `n + 1`, exactly the widths at least `n` serve
every head and every subsequent choice of selector and bit index. -/
theorem exact_cost (n b : ℕ) : (∃ p : Handoff n b, p.Correct) ↔ n ≤ b := by
  constructor
  · rintro ⟨p, correct⟩
    exact (PrefixParity.fixed_handoff_iff n b).mp
      ⟨p.send, fun msg j => p.read msg true j, fun x j => correct x true j⟩
  · intro fits
    let send (x : Fin n → Bool) (i : Fin b) := if h : i.val < n then x ⟨i, h⟩ else false
    let read (msg : Fin b → Bool) := answer (fun i : Fin n => msg (i.castLE fits))
    refine ⟨⟨send, read⟩, fun x e j => ?_⟩
    simp [send, read]

end Landfall.CircuitInterface
