import Arithmetic.CarryClock

/-! Uniform recurrence of an irrational rotation of the unit circle. -/
namespace Landfall.RotationVisits

local notation "Circle₁" => AddCircle (1 : ℝ)

/-- A single finite waiting bound works for every starting phase on the circle. -/
theorem uniform_rotation_visit {θ : ℝ} (irr : Irrational θ) {J : Set Circle₁}
    (opn : IsOpen J) (nonempty : J.Nonempty) :
    ∃ M : ℕ, ∀ s : Circle₁, ∃ k ≤ M, s + k • (θ : Circle₁) ∈ J := by
  let U (k : ℕ) := (fun s : Circle₁ => s + k • (θ : Circle₁)) ⁻¹' J
  have cover : Set.univ ⊆ ⋃ k, U k := by
    intro s _
    obtain ⟨z, hz⟩ := nonempty
    have witness : ((fun t : Circle₁ => s + t) ⁻¹' J).Nonempty :=
      ⟨z - s, by simpa [Set.mem_preimage, add_comm s] using hz⟩
    obtain ⟨k, hk⟩ := (CarryClock.dense_multiples irr).exists_mem_open
      (opn.preimage (continuous_const.add continuous_id)) witness
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨ks, hks⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => opn.preimage (continuous_id.add continuous_const)) cover
  refine ⟨ks.sup id, fun s => ?_⟩
  obtain ⟨k, hk, hit⟩ := Set.mem_iUnion₂.mp (hks (Set.mem_univ s))
  exact ⟨k, Finset.le_sup (f := id) hk, hit⟩

end Landfall.RotationVisits
