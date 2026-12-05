import Arithmetic.ChaseWindows

/-! Comparing individual multiplications and comparing only post-halving endpoints
on the same walk, with the same committed reading and the same first piece. -/
namespace Landfall.ConsecutiveCopies

open CarryClock

local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "lg" => Real.logb 2
local notation "m" => (3 / 2 : ℝ)
local notation "X" => orbit m

/-- The advance Dido measures on the move out of the root. -/
noncomputable def firstPiece (f : ℝ → ℝ) : ℝ := f m - f 1

/-- The committed mark lifted by the actual number of halvings through this arrival. -/
noncomputable def lifted (f : ℝ → ℝ) (n : ℕ) : ℝ := f (X n) + turns m n

private theorem factor_mem : m ∈ Set.Ico 1 2 := by constructor <;> norm_num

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
    obtain ⟨k, hk⟩ := (dense_multiples irr).exists_mem_open
      (opn.preimage (continuous_const.add continuous_id)) witness
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨ks, hks⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => opn.preimage (continuous_id.add continuous_const)) cover
  refine ⟨ks.sup id, fun s => ?_⟩
  obtain ⟨k, hk, hit⟩ := Set.mem_iUnion₂.mp (hks (Set.mem_univ s))
  exact ⟨k, Finset.le_sup (f := id) hk, hit⟩

/-- Translate the start by minus the left endpoint. The same bound then hits every
interval of width δ inside the unit cell, from any arrival of the physical walk. -/
private theorem sample_intervals {δ : ℝ} (pos : 0 < δ) :
    ∃ M : ℕ, ∀ (i : ℕ) (a : ℝ), 0 ≤ a → a + δ ≤ 1 →
      ∃ j ≤ M, lg (X (i + j)) ∈ Set.Ioo a (a + δ) := by
  have irr : Irrational (lg m) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      rational_factor (q := 3 / 2) (by norm_num) (by norm_num)
  have opn : IsOpen ((↑) '' Set.Ioo 0 δ : Set Circle₁) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨M, visit⟩ := uniform_rotation_visit irr opn ((Set.nonempty_Ioo.mpr pos).image _)
  refine ⟨M, fun i a ha upper => ?_⟩
  obtain ⟨j, hj, w, hw, eq⟩ := visit (i • (lg m : Circle₁) - (a : Circle₁))
  have phase : ((a + w : ℝ) : Circle₁) = (lg (X (i + j)) : Circle₁) := by
    rw [AddCircle.coe_add, eq, orbit_phase factor_mem, add_nsmul]
    abel
  have mem : a + w ∈ Set.Ico 0 (0 + (1 : ℝ)) := by
    constructor <;> linarith [hw.1, hw.2]
  have same := (AddCircle.coe_eq_coe_iff_of_mem_Ico mem
    (by simpa using log_mem (orbit_mem factor_mem (i + j)))).mp phase
  exact ⟨j, hj, by rw [← same]; constructor <;> linarith [hw.1, hw.2]⟩

private theorem lifted_succ (f : ℝ → ℝ) (n : ℕ) :
    lifted f (n + 1) = lifted f n + stride f m (X n) := by
  rw [lifted, lifted, stride, orbit_succ, turns_succ, Nat.cast_add]
  ring

private theorem log_lifted (n : ℕ) : lifted lg n = n * lg m := by
  rw [lifted, log_orbit factor_mem]
  ring

/-- Every prefix of one good run pays that many copies from its own starting mark. -/
private theorem run_lifted {f : ℝ → ℝ} {i L : ℕ}
    (good : ∀ j < L, stride f m (X (i + j)) = firstPiece f) :
    ∀ j ≤ L, lifted f (i + j) = lifted f i + j * firstPiece f := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [Nat.add_succ, lifted_succ, ih (by omega), good j (by omega), Nat.cast_succ]
    ring

/-- Arbitrarily long runs of successful individual comparisons determine both the
original piece and the fixed monotone reading everywhere on the binade. -/
theorem long_runs_force_reading {f : ℝ → ℝ} (rooted : Rooted f)
    (mono : MonotoneOn f (Set.Ico 1 2))
    (runs : ∀ L : ℕ, 1 ≤ L → ∃ i : ℕ, ∀ j < L, stride f m (X (i + j)) = firstPiece f) :
    firstPiece f = lg m ∧ Set.EqOn f lg (Set.Ico 1 2) := by
  have rate : firstPiece f = lg m := by
    apply ChaseWitnesses.long_windows_force_rate factor_mem
      (q := fun n => f (X n)) (fun n => rooted.2 _ (orbit_mem factor_mem n))
    intro N
    obtain ⟨i, good⟩ := runs (N + 1) (by omega)
    refine ⟨i, N + 1, by omega, ?_⟩
    have span := run_lifted good (N + 1) le_rfl
    dsimp only [lifted] at span
    linarith
  refine ⟨rate, fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl | above
  · simpa using rooted.1
  let t := lg x
  have tpos : 0 < t := Real.logb_pos (by norm_num) above
  have tlt : t < 1 := (log_mem hx).2
  change f x = t
  by_contra wrong
  let δ := min (|f x - t| / 2) (min t (1 - t))
  have pos : 0 < δ := lt_min (half_pos (abs_pos.mpr (sub_ne_zero.mpr wrong)))
    (lt_min tpos (sub_pos.mpr tlt))
  have gap : δ ≤ |f x - t| / 2 := min_le_left _ _
  have left : δ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have right : δ ≤ 1 - t := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hit⟩ := sample_intervals pos
  obtain ⟨i, good⟩ := runs (M + 1) (by omega)
  let e := f (X i) - lg (X i)
  -- Every sample below uses this run and its one additive error.
  have sample (a : ℝ) (ha : 0 ≤ a) (hb : a + δ ≤ 1) :
      ∃ y ∈ Set.Ico 1 2, lg y ∈ Set.Ioo a (a + δ) ∧ f y = lg y + e := by
    obtain ⟨j, hj, sampled⟩ := hit i a ha hb
    refine ⟨X (i + j), orbit_mem factor_mem _, sampled, ?_⟩
    have span := run_lifted good j (by omega)
    rw [rate] at span
    dsimp only [lifted] at span
    dsimp only [e]
    rw [log_orbit factor_mem, log_orbit factor_mem, Nat.cast_add, add_mul]
    linarith
  obtain ⟨lo, hlo, nearZero, elo⟩ := sample 0 le_rfl (by linarith)
  obtain ⟨hi, hhi, nearOne, ehi⟩ := sample (1 - δ) (by linarith) (by linarith)
  have lower : -δ < e := by linarith [nearZero.2, (rooted.2 lo hlo).1]
  have upper : e < δ := by linarith [nearOne.1, (rooted.2 hi hhi).2]
  obtain ⟨u, hu, below, eu⟩ := sample (t - δ) (by linarith) (by linarith)
  obtain ⟨v, hv, abovePhase, ev⟩ := sample t tpos.le (by linarith)
  have ordered {a b : ℝ} (ha : a ∈ Set.Ico 1 2) (hb : b ∈ Set.Ico 1 2) (h : lg a < lg b) :
      f a ≤ f b := mono ha hb ((Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le hb.1)).mp h).le
  have before := ordered hu hx (show lg u < t by linarith [below.2])
  have after := ordered hx hv abovePhase.1
  have close : |f x - t| < 2 * δ := by
    rw [abs_lt]
    constructor <;> linarith [below.1, abovePhase.2]
  linarith

/-- Leave all positions through the first arrival alone and bend the upper part
of the binade while fixing its limiting right endpoint. -/
noncomputable def bend (x : ℝ) : ℝ := if x ≤ m then x else m + 2 * (x - m) ^ 2

noncomputable def rival (x : ℝ) : ℝ := lg (bend x)

private theorem bend_increasing : StrictMono bend := by
  intro x y hxy
  unfold bend
  split_ifs with hx hy hy
  · exact hxy
  · linarith [sq_pos_of_pos (sub_pos.mpr (lt_of_not_ge hy))]
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < x + y - 3 by linarith)]

private theorem rival_installed : Rooted rival ∧ StrictMonoOn rival (Set.Ico 1 2) := by
  have one : bend 1 = 1 := by norm_num [bend]
  have two : bend 2 = 2 := by norm_num [bend]
  have maps {x : ℝ} (hx : x ∈ Set.Ico 1 2) : bend x ∈ Set.Ico 1 2 := by
    exact ⟨one ▸ bend_increasing.monotone hx.1, two ▸ bend_increasing hx.2⟩
  refine ⟨⟨by simp [rival, one], fun x hx => Set.Ico_subset_Icc_self (log_mem (maps hx))⟩, ?_⟩
  intro x hx y _ hxy
  exact Real.logb_lt_logb (by norm_num) (zero_lt_one.trans_le (maps hx).1) (bend_increasing hxy)

private theorem post_halving_lifted {i : ℕ} (half : carry m (X i) = 1) :
    lifted rival (i + 1) = ((i + 1 : ℕ) : ℝ) * lg m := by
  have wraps : ¬ m * X i < 2 := by
    intro stays
    simp [carry, stays] at half
  have below : X (i + 1) < m := by
    rw [orbit_succ, step, if_neg wraps]
    linarith [(orbit_mem factor_mem i).2]
  simpa only [lifted, rival, bend, if_pos below.le] using log_lifted (i + 1)

/-- The two halved arrivals at ticks 2 and 4 enclose an unhalved multiplication.
The rival sends its input at that middle arrival strictly below the native one. -/
theorem three_arrivals :
    X 2 = 9 / 8 ∧ X 3 = 27 / 16 ∧ X 4 = 81 / 64 ∧
    carry m (X 1) = 1 ∧ carry m (X 2) = 0 ∧ carry m (X 3) = 1 ∧
    bend (X 3) = 201 / 128 := by
  norm_num [orbit, step, carry, bend]

/-- Every pair of post-halving endpoints pays the correct number of original
pieces. The two-copy span from 2 to 4 passes even though both of its moves fail. -/
theorem halving_endpoint_counterexample :
    Rooted rival ∧ StrictMonoOn rival (Set.Ico 1 2) ∧ firstPiece rival = lg m ∧
    (∀ i j : ℕ, carry m (X i) = 1 → carry m (X j) = 1 →
      lifted rival (j + 1) - lifted rival (i + 1) = ((j : ℝ) - i) * firstPiece rival) ∧
    rival (X 3) < lg (X 3) ∧ lifted rival 4 - lifted rival 2 = 2 * firstPiece rival ∧
    stride rival m (X 2) < firstPiece rival ∧ firstPiece rival < stride rival m (X 3) := by
  have piece : firstPiece rival = lg m := by norm_num [firstPiece, rival, bend]
  have pairs (i j : ℕ) (hi : carry m (X i) = 1) (hj : carry m (X j) = 1) :
      lifted rival (j + 1) - lifted rival (i + 1) = ((j : ℝ) - i) * firstPiece rival := by
    rw [post_halving_lifted hj, post_halving_lifted hi, piece]
    push_cast
    ring
  obtain ⟨_, mid, _, half₂, _, half₄, bent⟩ := three_arrivals
  have wrong : rival (X 3) < lg (X 3) := by
    rw [rival, bent, mid]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have under : lifted rival 3 < 3 * lg m := calc
    lifted rival 3 < lifted lg 3 := add_lt_add_of_lt_of_le wrong le_rfl
    _ = 3 * lg m := by simpa only [Nat.cast_ofNat] using log_lifted 3
  have at₂ : lifted rival 2 = 2 * lg m := by simpa using post_halving_lifted half₂
  have at₄ : lifted rival 4 = 4 * lg m := by simpa using post_halving_lifted half₄
  refine ⟨rival_installed.1, rival_installed.2, piece, pairs, wrong, ?_, ?_, ?_⟩
  · linarith only [at₂, at₄, piece]
  · linarith [lifted_succ rival 2]
  · linarith [lifted_succ rival 3]

end Landfall.ConsecutiveCopies
