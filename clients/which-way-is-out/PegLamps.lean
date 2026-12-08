import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PegLamps

inductive Side where
  | left | right

def beyond (side : Side) (r : ℕ) (x : ℝ) : Prop :=
  match side with
  | .left => x < -(r : ℝ)
  | .right => (r : ℝ) < x

def Outside (r : ℕ) (x : ℝ) : Prop := beyond .left r x ∨ beyond .right r x

def Eventually (p : ℕ → Prop) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ t ≥ N, p t

def Escapes (x : ℕ → ℝ) : Prop := ∀ r, Eventually fun t => Outside r (x t)

def AtEnd (side : Side) (x : ℕ → ℝ) : Prop :=
  ∀ r, Eventually fun t => beyond side r (x t)

def AtFinite (a : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Eventually fun t => a - ε < x t ∧ x t < a + ε

private theorem eventually_both {p q : ℕ → Prop} (hp : Eventually p) (hq : Eventually q) :
    Eventually (fun t => p t ∧ q t) := by
  obtain ⟨i, hi, pi⟩ := hp
  obtain ⟨j, _, qj⟩ := hq
  exact ⟨max i j, by omega, fun t ht => ⟨pi t (by omega), qj t (by omega)⟩⟩

/-- Fix the direction before asking for a cutoff. Peg zero reads the sign. -/
theorem signed_end_iff (x : ℕ → ℝ) (escape : Escapes x) (side : Side) :
    AtEnd side x ↔ Eventually (fun t => beyond side 0 (x t)) := by
  constructor
  · exact fun h => h 0
  · intro sign r
    obtain ⟨N, pos, tail⟩ := eventually_both sign (escape r)
    refine ⟨N, pos, fun t ht => ?_⟩
    obtain ⟨hs, hl | hr⟩ := tail t ht <;> cases side <;>
      simp only [beyond, Nat.cast_zero] at * <;> linarith [Nat.cast_nonneg (α := ℝ) r]

theorem escape_excludes_finite (x : ℕ → ℝ) (escape : Escapes x) (a : ℝ) : ¬ AtFinite a x := by
  intro near
  obtain ⟨r, wide⟩ := exists_nat_gt (|a| + 1)
  obtain ⟨N, _, tail⟩ := eventually_both (escape r) (near 1 zero_lt_one)
  obtain ⟨hl | hr, lo, hi⟩ := tail N (le_refl N) <;>
    simp only [beyond] at * <;> linarith [le_abs_self a, neg_le_abs a]

/-- Tick one reports one. The sign reverses at each subsequent tick. -/
def opening (t : ℕ) : ℝ := if t % 2 = 0 then -(t : ℝ) else (t : ℝ)

theorem opening_threshold (r t : ℕ) : Outside r (opening t) ↔ r < t := by
  have hr := Nat.cast_nonneg (α := ℝ) r
  have ht := Nat.cast_nonneg (α := ℝ) t
  by_cases even : t % 2 = 0
  · have dark : ¬ (r : ℝ) < -(t : ℝ) := by linarith
    simp [Outside, beyond, opening, even, dark]
  · have dark : ¬ (t : ℝ) < -(r : ℝ) := by linarith
    simp [Outside, beyond, opening, even, dark]

theorem ticks_three_to_five : ¬ Outside 3 (opening 3) ∧
    beyond .left 3 (opening 4) ∧ beyond .right 3 (opening 5) := by
  norm_num [Outside, beyond, opening]

theorem opening_witness (r : ℕ) : ∀ t ≥ r + 1, Outside r (opening t) :=
  fun t ht => (opening_threshold r t).2 (by omega)

theorem opening_escapes : Escapes opening :=
  fun r => ⟨r + 1, Nat.zero_lt_succ _, opening_witness r⟩

theorem opening_late_pair (r N : ℕ) :
    ∃ t > N, beyond .left r (opening t) ∧ beyond .right r (opening (t + 1)) := by
  let t := 2 * (N + r + 1)
  have even : t % 2 = 0 := by dsimp [t]; omega
  have odd : (t + 1) % 2 ≠ 0 := by omega
  refine ⟨t, by dsimp [t]; omega, ?_, ?_⟩
  · simp only [beyond, opening, even, if_true, neg_lt_neg_iff]
    exact_mod_cast (show r < t by dsimp [t]; omega)
  · simp only [beyond, opening, odd, if_false]
    exact_mod_cast (show r < t + 1 by dsimp [t]; omega)

theorem opening_no_signed_end (side : Side) : ¬ AtEnd side opening := by
  intro endPoint
  obtain ⟨N, _, sign⟩ := endPoint 0
  obtain ⟨t, later, hl, hr⟩ := opening_late_pair 0 N
  cases side with
  | left => exact lt_asymm hr (by simpa [beyond] using sign (t + 1) (by omega))
  | right => exact lt_asymm (by simpa [beyond] using sign t (by omega)) (by simpa [beyond] using hl)

end PegLamps
