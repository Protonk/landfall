import Arithmetic.ClockFold

namespace Landfall.InternalGrid

open Suffix (pack Tail)
open WindowLaw ClockFold

def HalfLevels {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ) :
    (d : ℕ) → (ι → ℝ) → (κ → ℝ) → Prop
  | 0, _, _ => True
  | d+1, x, y =>
    (∀ j : Tail d,
      eventMass w (fun i => answer (windowShift (pack false j)) (x i)) =
      eventMass v (fun i => answer (windowShift (pack false j)) (y i))) ∧
      HalfLevels w v d (fun i => advance (x i)) (fun i => advance (y i))

theorem half_supplies_levels {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ)
    (ht : ∑ i, w i = ∑ i, v i) (d : ℕ) (x : ι → ℝ) (y : κ → ℝ)
    (h : HalfLevels w v d x y) : Levels w v d x y := by
  induction d generalizing x y with
  | zero => trivial
  | succ d ih =>
    obtain ⟨low, later⟩ := h
    refine ⟨?_, ih _ _ later⟩
    intro p
    obtain ⟨j,rfl⟩ := (windowShift_involutive d).surjective p
    obtain ⟨b,s,rfl⟩ := Suffix.address_cases j
    cases b
    · exact low s
    · rw [registered_eventMass, registered_eventMass]
      have antipode : pack false s + half d = pack true s := by
        apply Fin.ext
        have bound := (pack true s).isLt
        simpa [Fin.val_add, pack, half, Nat.add_comm s.val] using Nat.mod_eq_of_lt bound
      have suma := opposite_windowMass (cellMass d w x) (pack false s)
      have sumb := opposite_windowMass (cellMass d v y) (pack false s)
      rw [antipode, total_cell_mass] at suma sumb
      have kept := low s
      rw [registered_eventMass, registered_eventMass] at kept
      linarith only [ht, kept, suma, sumb]

theorem half_reconstructs {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (v : κ → ℝ)
    (ht : ∑ i, w i = ∑ i, v i) (d : ℕ) (x : ι → ℝ) (y : κ → ℝ)
    (h : HalfLevels w v d x y) : mass d w x = mass d v y :=
  levels_reconstruct _ _ ht _ _ _ (half_supplies_levels _ _ ht _ _ _ h)

end Landfall.InternalGrid
