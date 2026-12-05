import Arithmetic.RotationVisits

/-! The openings numbered by an arithmetic progression of heard halvings.
The count and the logarithmic coordinates index the proof. A caller only
needs a residue counter advanced at each halving. -/
namespace Landfall.HalvingVisits

open CarryClock Set

local notation "L" => Real.logb 2
local notation "Circle₁" => AddCircle (1 : ℝ)

/-- The first tick to reach turn `k` closes a halving, and lands below `m`. -/
private theorem opening_at_count {m : ℝ} (hm : m ∈ Ioo 1 2) {k : ℕ} (hk : 0 < k) :
    ∃ n, carry m (orbit m n) = 1 ∧ turns m (n + 1) = k ∧ orbit m (n + 1) ∈ Ico 1 m := by
  have bin : m ∈ Ico 1 2 := ⟨hm.1.le, hm.2⟩
  have pos := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hm.1
  obtain ⟨N, above⟩ := exists_nat_gt ((k : ℝ) / L m)
  have ex : ∃ n, k ≤ turns m n := by
    refine ⟨N, ?_⟩
    have h : (k : ℤ) ≤ ⌊(N : ℝ) * L m⌋ := Int.le_floor.mpr (by
      exact_mod_cast ((div_lt_iff₀ pos).mp above).le)
    rw [turns_floor bin] at h
    exact_mod_cast h
  obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 1 := by
    cases h : Nat.find ex with
    | zero => simpa [h, hk.not_ge] using Nat.find_spec ex
    | succ n => exact ⟨n, rfl⟩
  have before : ¬ k ≤ turns m n := Nat.find_min ex (by omega)
  have after := Nat.find_spec ex
  rw [hn, turns_succ] at after
  have wraps : ¬ m * orbit m n < 2 := by
    intro stays
    simp [carry, stays] at after
    exact before after
  have half : carry m (orbit m n) = 1 := if_neg wraps
  rw [half] at after
  refine ⟨n, half, by rw [turns_succ, half]; omega, (orbit_mem bin _).1, ?_⟩
  rw [orbit_succ, step, if_neg wraps]
  linarith [mul_lt_mul_of_pos_left (orbit_mem bin n).2 (zero_lt_one.trans hm.1)]

/-- Calling every `d`th halving, beginning at any positive report number,
gives openings dense in the entire post-halving interval. -/
theorem spaced_openings_dense {m : ℝ} (hm : m ∈ Ioo 1 2) (irr : Irrational (L m))
    {first d : ℕ} (start : 0 < first) (spacing : d ≠ 0) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m) :
    ∃ n j : ℕ, carry m (orbit m n) = 1 ∧ turns m (n + 1) = first + d * j ∧
      orbit m (n + 1) ∈ Ioo a b := by
  have two : (1 : ℝ) < 2 := by norm_num
  have pos := Real.logb_pos two hm.1
  have apos := zero_lt_one.trans_le ha
  have bpos := apos.trans hab
  have width : L a / L m < L b / L m :=
    div_lt_div_of_pos_right (Real.logb_lt_logb two apos hab) pos
  obtain ⟨_, visit⟩ := RotationVisits.uniform_rotation_visit (irr.natCast_div spacing).neg
    (QuotientAddGroup.isOpenMap_coe _ (isOpen_Ioo (a := L a / L m) (b := L b / L m)))
    ((nonempty_Ioo.mpr width).image _)
  obtain ⟨j, _, z, hz, phase⟩ := visit ((-((first : ℝ) / L m) : ℝ) : Circle₁)
  obtain ⟨n, half, count, inside⟩ := opening_at_count hm (k := first + d * j) (by omega)
  have bin : m ∈ Ico 1 2 := ⟨hm.1.le, hm.2⟩
  have lift : L (orbit m (n + 1)) / L m =
      (n + 1 : ℕ) + (-((first : ℝ) / L m) + j * (-((d : ℝ) / L m))) := by
    rw [log_orbit bin, count]
    push_cast
    field_simp
    ring
  have turn : (((n + 1 : ℕ) : ℝ) : Circle₁) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨(n : ℤ) + 1, by simp⟩
  have eq : (z : Circle₁) = ((L (orbit m (n + 1)) / L m : ℝ) : Circle₁) := by
    rw [lift, AddCircle.coe_add, turn, zero_add, AddCircle.coe_add, phase,
      ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have zmem : z ∈ Ico 0 (0 + (1 : ℝ)) := ⟨(div_nonneg (Real.logb_nonneg two ha) pos.le).trans
    hz.1.le, by simpa using hz.2.trans_le ((div_le_one pos).mpr
      ((Real.logb_le_logb two bpos (zero_lt_one.trans hm.1)).mpr hb))⟩
  have xpos := zero_lt_one.trans_le inside.1
  have xmem : L (orbit m (n + 1)) / L m ∈ Ico 0 (0 + (1 : ℝ)) :=
    ⟨div_nonneg (Real.logb_nonneg two inside.1) pos.le,
      by simpa using (div_lt_one pos).mpr (Real.logb_lt_logb two xpos inside.2)⟩
  rw [(AddCircle.coe_eq_coe_iff_of_mem_Ico zmem xmem).mp eq] at hz
  exact ⟨n, j, half, count,
    (Real.logb_lt_logb_iff two apos xpos).mp ((div_lt_div_iff_of_pos_right pos).mp hz.1),
    (Real.logb_lt_logb_iff two xpos bpos).mp ((div_lt_div_iff_of_pos_right pos).mp hz.2)⟩

end Landfall.HalvingVisits
