import Arithmetic.SixBit

namespace Landfall.ReadingPair

open LastBit (cutPrefix residual increment)

noncomputable def mark (p : List Bool) := SquareCarry.edge p.length (Reader.address p)

theorem mark_zero (p : List Bool) : mark (p ++ [false]) = mark p := by
  unfold mark
  rw [LastBit.edge_snoc]
  simp

theorem taken_increment (p : List Bool) :
    residual (p ++ [true]) - residual p = increment p.length (Reader.address p) := by
  have same : residual (p ++ [false]) = residual p := congrArg correction (mark_zero p)
  rw [← same, LastBit.residual_increment]

/-- The accumulated charge at a prefix and after its continuation by an incoming 1. -/
def readingPair {σ : Type} (M : SixBit.Machine σ) (w : Reader.Charge σ) (p : List Bool) : ℝ × ℝ :=
  (Reader.run M.step w 0 M.start p, Reader.run M.step w 0 M.start (p ++ [true]))

theorem next_reading {σ} (M : SixBit.Machine σ) (w : Reader.Charge σ) (p : List Bool) :
    (readingPair M w p).2 = (readingPair M w p).1 + w p.length (Reader.stateAfter M.step 0 M.start p) true := by
  simp [readingPair, Reader.run_snoc]

def Accurate {σ} (M : SixBit.Machine σ) (w : Reader.Charge σ) (p : List Bool) (α β : ℝ) : Prop :=
  |(readingPair M w p).1 - residual p| ≤ α ∧ |(readingPair M w p).2 - residual (p ++ [true])| ≤ β

theorem merged_readings {σ} {M : SixBit.Machine σ} {w : Reader.Charge σ} {m : ℕ}
    {p q : List Bool} {α β : ℝ} (hp : p.length = m) (hq : q.length = m)
    (merge : Reader.stateAfter M.step 0 M.start p = Reader.stateAfter M.step 0 M.start q)
    (fp : Accurate M w p α β) (fq : Accurate M w q α β) :
    |increment m (Reader.address p) - increment m (Reader.address q)| ≤ 2 * (α + β) := by
  have row {v : List Bool} (len : v.length = m) (fit : Accurate M w v α β) :
      |increment m (Reader.address v) - w m (Reader.stateAfter M.step 0 M.start v) true| ≤ α + β := by
    have first := abs_le.mp fit.1
    have last := abs_le.mp fit.2
    rw [next_reading] at last
    rw [← len, ← taken_increment]
    exact abs_le.mpr ⟨by linarith [first.1, last.2], by linarith [first.2, last.1]⟩
  have a := abs_le.mp (row hp fp)
  have b := abs_le.mp (row hq fq)
  rw [merge] at a
  exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

theorem exact_states_injective {σ} {M : SixBit.Machine σ} {w : Reader.Charge σ} {m : ℕ}
    (fit : ∀ p : Fin m → Bool, Accurate M w (List.ofFn p) 0 0) :
    Function.Injective (fun p : Fin m → Bool => Reader.stateAfter M.step 0 M.start (List.ofFn p)) := by
  intro p q h
  have bound := merged_readings List.length_ofFn List.length_ofFn h (fit p) (fit q)
  rw [add_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at bound
  exact List.ofFn_injective (Reader.address_injective_at_length (by simp)
    ((LastBit.increment_strictAnti m).injective bound))

theorem exact_state_count {σ} [Fintype σ] {M : SixBit.Machine σ} {w : Reader.Charge σ} {m : ℕ}
    (fit : ∀ p : Fin m → Bool, Accurate M w (List.ofFn p) 0 0) : 2 ^ m ≤ Fintype.card σ := by
  simpa using Fintype.card_le_of_injective _ (exact_states_injective fit)

theorem named_marks :
    (mark (cutPrefix false), mark (cutPrefix false ++ [true])) = (1, 65 / 64) ∧
    (mark (cutPrefix true), mark (cutPrefix true ++ [true])) = (19 / 16, 77 / 64) := by
  norm_num [mark, cutPrefix, SquareCarry.edge, Reader.address, List.foldl, Bool.toNat]

/-- Tick three writes a row charge. On the taken 1, tick six reads the old register. -/
def weights (row rise : Bool → ℝ) : Reader.Charge Division.DigitState :=
  fun i s b => if i = 2 then row b else if i = 5 && b then rise s.quotient else 0

theorem realized_readings (hold : Bool) (row rise : Bool → ℝ) (u : Bool) :
    readingPair (SixBit.register false hold) (weights row rise) (cutPrefix u) =
      (row u, row u + rise (if hold then u else false)) := by
  cases hold <;> cases u <;> simp [readingPair, cutPrefix, Reader.run, weights, SixBit.register] <;> rfl

theorem final_only_exact (t : Bool → ℝ) :
    ∃ w, ∀ u, (readingPair (SixBit.register false false) w (cutPrefix u)).2 = t u := by
  exact ⟨weights t (fun _ => 0), fun u => by simp [realized_readings]⟩

noncomputable def delta : ℝ := Real.logb 2 (1235 / 1232)
private noncomputable def rise (u : Bool) := increment 5 (if u then 6 else 0)
private noncomputable def meanRise := (rise false + rise true) / 2

private theorem gap : rise false - rise true = delta := LastBit.increment_gap
private theorem delta_pos : 0 < delta := Real.logb_pos (by norm_num) (by norm_num)
private theorem target_after (u : Bool) :
    residual (cutPrefix u ++ [true]) = residual (cutPrefix u) + rise u := by
  have h := taken_increment (cutPrefix u)
  cases u <;> apply sub_eq_iff_eq_add'.mp h

private theorem overwrite_lower {w α β} (fit : ∀ u, Accurate (SixBit.register false false) w (cutPrefix u) α β) :
    delta ≤ 2 * (α + β) := by
  have merge : Reader.stateAfter (SixBit.register false false).step 0 Division.initial (cutPrefix false) =
      Reader.stateAfter (SixBit.register false false).step 0 Division.initial (cutPrefix true) := by decide
  have h := merged_readings (m := 5) rfl rfl merge (fit false) (fit true)
  change |rise false - rise true| ≤ 2 * (α + β) at h
  simpa [gap, abs_of_pos delta_pos] using h

/-- Shift the earlier readings oppositely by a quarter gap and charge the mean advance. -/
noncomputable def commonWeights := weights
  (fun u => residual (cutPrefix u) + (if u then - delta / 4 else delta / 4)) (fun _ => meanRise)
/-- Read the exact residual at the cut and charge the mean advance. -/
noncomputable def pinnedWeights := weights (fun u => residual (cutPrefix u)) (fun _ => meanRise)

theorem binding_common_iff (τ : ℝ) :
    (∃ w, ∀ u, Accurate (SixBit.register false false) w (cutPrefix u) τ τ) ↔ delta / 4 ≤ τ := by
  constructor
  · rintro ⟨w, fit⟩; linarith [overwrite_lower fit]
  · intro ht
    refine ⟨commonWeights, fun u => ?_⟩
    simp only [Accurate, commonWeights, realized_readings, target_after, meanRise, abs_le]
    cases u <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> constructor <;> linarith [gap, delta_pos]

theorem binding_pinned_iff (β : ℝ) :
    (∃ w, ∀ u, Accurate (SixBit.register false false) w (cutPrefix u) 0 β) ↔ delta / 2 ≤ β := by
  constructor
  · rintro ⟨w, fit⟩; linarith [overwrite_lower fit]
  · intro ht
    refine ⟨pinnedWeights, fun u => ?_⟩
    simp only [Accurate, pinnedWeights, realized_readings, target_after, meanRise, sub_self,
      abs_zero, le_refl, true_and, abs_le]
    cases u <;> constructor <;> linarith [gap, delta_pos]

theorem hold_exact (before after : Bool → ℝ) :
    ∃ w, ∀ u, readingPair (SixBit.register false true) w (cutPrefix u) = (before u, after u) := by
  refine ⟨weights before (fun u => after u - before u), fun u => ?_⟩
  simp [realized_readings]

/-- Specialize the two exact experiments to the logarithmic residuals of the two named prefixes. -/
theorem exact_named_witnesses :
    (∃ w, ∀ u, (readingPair (SixBit.register false false) w (cutPrefix u)).2 =
      residual (cutPrefix u ++ [true])) ∧
    (∃ w, ∀ u, Accurate (SixBit.register false true) w (cutPrefix u) 0 0) := by
  refine ⟨final_only_exact _, ?_⟩
  obtain ⟨w, hw⟩ := hold_exact (fun u => residual (cutPrefix u)) (fun u => residual (cutPrefix u ++ [true]))
  exact ⟨w, fun u => by simp [Accurate, hw]⟩

end Landfall.ReadingPair
