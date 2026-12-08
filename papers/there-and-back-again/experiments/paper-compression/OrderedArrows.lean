import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Compression

variable (mark : ℝ → ℝ → Prop) (arrow : ℝ → ℝ → ℝ → Prop)
    (θ h L U : ℝ)
    (order : ∀ x v y w, mark x v → mark y w → x ≤ y → v ≤ w)
    (checked : ∀ s a b, arrow s a b →
      mark s a ∧ mark (s + θ) b ∧ L ≤ b - a ∧ b - a ≤ U)
    (cover : ∀ x, (∃ s a b, x - h ≤ s ∧ s ≤ x ∧ arrow s a b) ∧
                  (∃ s a b, x ≤ s ∧ s ≤ x + h ∧ arrow s a b))

include order checked cover

/-- A checked arrow gives its start, its issued height and its arrival height.
The two chains use only issued marks, even when the tested starts have gaps. -/
theorem bracket_after
    (t v : ℝ) (start : mark t v) (n : ℕ) :
    (∃ x y, mark x y ∧ t + n * (θ - h) ≤ x ∧ y ≤ v + n * U) ∧
    (∃ x y, mark x y ∧ x ≤ t + n * (θ + h) ∧ v + n * L ≤ y) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ⟨⟨t, v, start, le_rfl, le_rfl⟩, ⟨t, v, start, le_rfl, le_rfl⟩⟩
  | succ n ih =>
    obtain ⟨⟨x, y, xy, xpos, yhi⟩, ⟨z, w, zw, zpos, wlo⟩⟩ := ih
    obtain ⟨s, a, b, smin, sx, first⟩ := (cover x).1
    obtain ⟨r, c, d, zr, rmax, second⟩ := (cover z).2
    obtain ⟨sa, sb, _, bhi⟩ := checked s a b first
    obtain ⟨rc, rd, dlo, _⟩ := checked r c d second
    have ay := order s a x y sa xy sx
    have wc := order z w r c zw rc zr
    refine ⟨⟨s + θ, b, sb, ?_, ?_⟩, ⟨r + θ, d, rd, ?_, ?_⟩⟩ <;>
      simp only [Nat.cast_succ, add_mul, one_mul] <;> linarith

/-- Supply two anchors and count no more than B arrows from either.
The exact landmarks bracket the target with a margin for the missed starts. -/
theorem landmark_squeeze (t v i j B G e : ℝ) (m n : ℕ)
    (target : mark t v) (low_anchor : mark i i) (high_anchor : mark j j)
    (hh : 0 ≤ h) (he : 0 ≤ e) (step_lo : θ - e ≤ L) (step_hi : U ≤ θ + e)
    (hm : (m : ℝ) ≤ B) (hn : (n : ℝ) ≤ B)
    (low : t - B*h - G ≤ i + m*θ ∧ i + m*θ ≤ t - B*h)
    (high : t + B*h ≤ j + n*θ ∧ j + n*θ ≤ t + B*h + G) :
    |v - t| ≤ G + B*(h + e) := by
  obtain ⟨x, y, xy, xpos, yhi⟩ :=
    (bracket_after mark arrow θ h L U order checked cover j j high_anchor n).1
  obtain ⟨z, w, zw, zpos, wlo⟩ :=
    (bracket_after mark arrow θ h L U order checked cover i i low_anchor m).2
  have tx : t ≤ x := by linarith [high.1, mul_le_mul_of_nonneg_right hn hh]
  have zt : z ≤ t := by linarith [low.2, mul_le_mul_of_nonneg_right hm hh]
  apply abs_le.mpr
  constructor
  · linarith [order z w t v zw target zt, low.1, mul_le_mul_of_nonneg_right hm he,
      mul_le_mul_of_nonneg_left step_lo (Nat.cast_nonneg (α := ℝ) m)]
  · linarith [order t v x y target xy tx, high.2, mul_le_mul_of_nonneg_right hn he,
      mul_le_mul_of_nonneg_left step_hi (Nat.cast_nonneg (α := ℝ) n)]

end Compression
