import Arithmetic.CarryCells

/-! A receiver tests just the total carry on a window of at most W moves.
Each individual comparison may use its own starting mark in the closed turn. -/
namespace Landfall.FreshWindows

open CarryClock CarryCells Set

local notation "L" => Real.logb 2

def FitsFresh (m : ℝ) (W : ℕ) (ρ : ℝ) : Prop :=
  ∀ i d : ℕ, 0 < d → d ≤ W → ∃ s ∈ Icc (0 : ℝ) 1,
    s + d * ρ - ((turns m (i + d) : ℝ) - turns m i) ∈ Icc 0 1

/-- A window has the rooted count for its length plus a carry if its two
starting phases (of ticks i and d) sum to at least one. -/
private theorem extra_turn {m : ℝ} (hm : m ∈ Ico 1 2) (i d : ℕ) :
    (turns m (i + d) : ℤ) - turns m i - turns m d =
      ⌊L (orbit m i) + L (orbit m d)⌋ := by
  apply Eq.symm
  rw [Int.floor_eq_iff]
  have phase := log_mem (orbit_mem hm (i + d))
  rw [log_orbit hm] at phase
  rw [log_orbit hm, log_orbit hm]
  push_cast at phase ⊢
  constructor <;> linarith [phase.1, phase.2]

/-- Testing all windows, with an independent start for each, leaves precisely
the closed Farey cell read from the first W carries of the irrational walk. -/
theorem fitsFresh_iff_cell {m : ℝ} (hm : m ∈ Ico 1 2) (irr : Irrational (L m))
    {W : ℕ} (hW : 0 < W) (ρ : ℝ) :
    let I := SternBrocot.cell (read (arrival m) W)
    FitsFresh m W ρ ↔ ρ ∈ Icc I.left I.right := by
  dsimp only
  rw [← (candidates (log_mem hm) (arrival_produces hm) hW ρ).1]
  simp only [CarryCells.Fits, turns_floor hm, Int.cast_natCast]
  constructor
  · intro fresh d hd hW'
    obtain ⟨s, hs, upper⟩ := fresh 0 d hd hW'
    simp only [Nat.zero_add, turns_zero, Nat.cast_zero, sub_zero] at upper
    have pos : 0 < L (orbit m d) := Real.logb_pos (by norm_num)
      (lt_of_le_of_ne (orbit_mem hm d).1 (never_returns hm irr hd).symm)
    obtain ⟨i, lo, hi⟩ := dense_orbit hm irr (a := 1 - L (orbit m d)) (b := 1)
      (by linarith [(log_mem (orbit_mem hm d)).2]) (by linarith) le_rfl
    have floor : ⌊L (orbit m i) + L (orbit m d)⌋ = 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [(log_mem (orbit_mem hm d)).2]
    have count := extra_turn hm i d
    rw [floor] at count
    obtain ⟨t, ht, lower⟩ := fresh i d hd hW'
    have one : (turns m (i + d) : ℝ) - turns m i - turns m d = 1 := by exact_mod_cast count
    constructor <;> linarith [hs.1, upper.2, ht.2, lower.1]
  · intro fits i d hd hW'
    have interval := fits d hd hW'
    let s := L (orbit m i) + L (orbit m d)
    have bounds : 0 ≤ s ∧ s < 2 := by
      dsimp [s]
      have a := log_mem (orbit_mem hm i)
      have b := log_mem (orbit_mem hm d)
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have low : (0 : ℤ) ≤ ⌊s⌋ := Int.floor_nonneg.mpr bounds.1
    have high : ⌊s⌋ < (2 : ℤ) := Int.floor_lt.mpr (by exact_mod_cast bounds.2)
    have count : (turns m (i + d) : ℝ) - turns m i - turns m d = (⌊s⌋ : ℝ) := by
      exact_mod_cast extra_turn hm i d
    refine ⟨⌊s⌋, ⟨by exact_mod_cast low, by exact_mod_cast (by omega : ⌊s⌋ ≤ 1)⟩, ?_⟩
    constructor <;> linarith [interval.1, interval.2]

end Landfall.FreshWindows
