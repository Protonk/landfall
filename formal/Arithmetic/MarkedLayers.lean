import Arithmetic.DepartureMass

/-! Horizontal marks in the upper half-plane. Indices run through the whole layer.
An edge is recorded by its two oriented endpoints. -/
namespace Landfall.MarkedLayers

noncomputable def mark (a : ℝ) (d k : ℤ) : ℂ := ⟨a + k / (2:ℝ)^d, 1 / (2:ℝ)^d⟩

theorem mark_nat (a : ℝ) (d k : ℕ) :
    mark a d k = Departure.translatedMark a d k := by
  apply Complex.ext <;> simp [mark, Departure.translatedMark, TurnedMarks.mark]

noncomputable def edge (a : ℝ) (d k : ℤ) := (mark a d k, mark a d (k+1))

/-- Positive shift m sends index k in the second chart to index k+m in the first. -/
theorem mark_reindex {a b : ℝ} {d m : ℤ} (shift : (2:ℝ)^d * (b-a) = m) (k : ℤ) :
    mark b d k = mark a d (k+m) := by
  apply Complex.ext
  · change b + _ / _ = a + _ / _
    rw [Int.cast_add, ← shift]
    field_simp
    ring
  · rfl

theorem layer_eq_iff (a b : ℝ) (d : ℤ) :
    Set.range (mark a d) = Set.range (mark b d) ↔ ∃ m : ℤ, (2:ℝ)^d * (b-a) = m := by
  constructor
  · intro layers
    have mem : mark b d 0 ∈ Set.range (mark a d) := layers ▸ Set.mem_range_self _
    obtain ⟨m, eq⟩ := mem
    have re := congrArg Complex.re eq
    change a + (m : ℝ) / (2:ℝ)^d = b + (0:ℤ) / (2:ℝ)^d at re
    simp only [Int.cast_zero, zero_div, add_zero] at re
    field_simp at re
    exact ⟨m, by linarith⟩
  · rintro ⟨m, shift⟩
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k-m, by simpa using mark_reindex shift (k-m)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k+m, (mark_reindex shift k).symm⟩

theorem edge_reindex {a b : ℝ} {d m : ℤ} (shift : (2:ℝ)^d * (b-a) = m) (k : ℤ) :
    edge b d k = edge a d (k+m) := by
  unfold edge
  rw [mark_reindex shift k, mark_reindex shift (k+1)]
  congr 2
  omega

/-- Both endpoints of each ordered child match. The shift doubles at the next depth. -/
theorem child_reindex {a b : ℝ} {d m : ℤ} (shift : (2:ℝ)^d * (b-a) = m)
    (k : ℤ) (right : Bool) :
    edge b (d+1) (2*k + right.toNat) = edge a (d+1) (2*(k+m) + right.toNat) := by
  have nextShift : (2:ℝ)^(d+1) * (b-a) = ((2*m : ℤ) : ℝ) := by
    rw [zpow_add_one₀ (by norm_num), Int.cast_mul, Int.cast_ofNat, ← shift]
    ring
  rw [edge_reindex nextShift]
  congr 1
  omega

theorem half_shift (n : ℕ) : (2:ℝ)^((n:ℤ)+1) * (1/2 - 0) = ((2^n : ℤ) : ℝ) := by
  rw [zpow_add_one₀ (by norm_num), zpow_natCast]
  push_cast
  ring

theorem shared_layers (n : ℕ) :
    Set.range (mark 0 ((n:ℤ)+1)) = Set.range (mark (1/2) ((n:ℤ)+1)) :=
  (layer_eq_iff ..).2 ⟨_, half_shift n⟩

theorem parent_layers_differ : Set.range (mark 0 0) ≠ Set.range (mark (1/2) 0) := by
  intro same
  obtain ⟨m, eq⟩ := (layer_eq_iff ..).1 same
  norm_num at eq
  have odd : (2:ℝ)*m = 1 := by linarith
  have : (2:ℤ)*m = 1 := by exact_mod_cast odd
  omega

/-- The common edge of J has child index 1 over the unshifted parent and 0 over the
shifted parent. Their actual parent edges have distinct initial endpoints. -/
theorem parent_attachment :
    edge 0 1 (2*0+1) = edge (1/2) 1 (2*0+0) ∧ edge 0 0 0 ≠ edge (1/2) 0 0 := by
  constructor
  · exact (edge_reindex (a := 0) (b := 1/2) (d := 1) (m := 1) (by norm_num) 0).symm
  · intro eq
    have re := congrArg (fun e : ℂ × ℂ => e.1.re) eq
    norm_num [edge, mark] at re

/-- Restriction of a full integer layer to the very cells queried by DepartureMass. -/
theorem observed_edge (s : Bool) (n : ℕ) (k : Fin (2^n)) :
    DepartureMass.geometry s n k = Prod.map TurnedMarks.turn TurnedMarks.turn
      (edge (Departure.offset s) (↑(n+1 : ℕ)) (↑((!s).toNat * 2^n + k.val : ℕ))) := by
  simp only [DepartureMass.geometry, DepartureMass.edge, edge, mark_nat, ← Int.natCast_succ]

/-- An independent reconstruction of the equality of the actual observation tables:
restrict the full-layer shift, then turn both oriented endpoints. -/
theorem shared_observation : DepartureMass.geometry false = DepartureMass.geometry true := by
  funext n k
  rw [observed_edge, observed_edge]
  apply congrArg (Prod.map TurnedMarks.turn TurnedMarks.turn)
  simpa [Departure.offset, add_comm] using (edge_reindex (half_shift n) (k : ℤ)).symm

end Landfall.MarkedLayers
