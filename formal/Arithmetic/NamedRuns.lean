import Arithmetic.Pulse

namespace Landfall.NamedRuns

open Pulse
open LastBit (cutPrefix)
open SixBit (register)

/-- The common seven-pulse prefix, with its five leading zeros. -/
def seven : List Bool := [false, false, false, false, false, true, false]
def eight (u : Bool) : List Bool := seven ++ [!u]

/-- Native traces through the first missed pulse of each held approximation. -/
private def fromOne := eight false ++ [true, false, true]
private def fromNineteen := eight true ++ [true, true]

theorem named_ratios :
    nativeRatio (2 ^ (cutPrefix false).length + Reader.address (cutPrefix false)) = 65 / 64 ∧
    nativeRatio (2 ^ (cutPrefix true).length + Reader.address (cutPrefix true)) = 77 / 76 := by
  change nativeRatio 32 = _ ∧ nativeRatio 38 = _
  norm_num [nativeRatio]

private theorem long_reference :
    reference 11 (cutPrefix false) = fromOne ∧ reference 10 (cutPrefix true) = fromNineteen := by
  constructor
  · rw [reference, named_ratios.1]
    exact square_word_of_powers 65 64 (by decide) (by decide) (by decide) _ _ rfl
      (by decide +kernel) (by decide +kernel)
  · rw [reference, named_ratios.2]
    exact square_word_of_powers 77 76 (by decide) (by decide) (by decide) _ _ rfl
      (by decide +kernel) (by decide +kernel)

private theorem reference_take {p bits k i} (h : i ≤ k) (trace : reference k p = bits) :
    reference i p = List.take i bits := by
  simpa only [reference, take_word _ h] using congrArg (List.take i) trace

theorem native_eight (u : Bool) : reference 8 (cutPrefix u) = eight u := by
  cases u
  · exact reference_take (by decide : 8 ≤ 11) long_reference.1
  · exact reference_take (by decide : 8 ≤ 10) long_reference.2

theorem overwrite_seven (u : Bool) :
    Agrees (register false false) (fun _ _ _ => 0) (cutPrefix u) 7 := by
  have native : reference 7 (cutPrefix u) = seven := by
    exact (reference_take (by decide : 7 ≤ 8) (native_eight u)).trans (by cases u <;> rfl)
  rw [Agrees, segment_charge, add_zero, native]
  rw [show LastBit.spacing (cutPrefix u).length = 1 / 64 by norm_num [cutPrefix, LastBit.spacing]]
  exact phaseWord_of_interval (by norm_num : (1 / 64 : ℝ) ∈ Set.Ico 0 1) _ _ rfl (by
    change (2 : ℝ) ≤ _ ∧ _ < 2 + 1; norm_num)

/-- Uniform failure. Each possible delivered length is the same on these two histories. -/
theorem overwrite_eight (w : Reader.Charge Division.DigitState) :
    ∃ u, ¬Agrees (register false false) w (cutPrefix u) 8 := by
  by_contra! both
  have same := merged_segment (M := register false false) w (p := cutPrefix false) (q := cutPrefix true)
    (by rfl) (by decide)
  have eq := (both false).symm.trans ((congrArg (phaseWord 8) same).trans (both true))
  rw [native_eight, native_eight] at eq
  exact (by decide : eight false ≠ eight true) eq

theorem overwrite_horizon (k : ℕ) :
    (∃ w, ∀ u, Agrees (register false false) w (cutPrefix u) k) ↔ k ≤ 7 := by
  constructor
  · rintro ⟨w, fit⟩
    by_contra! large
    obtain ⟨u, miss⟩ := overwrite_eight w
    exact miss (agrees_shorter (by omega) (fit u))
  · exact fun le => ⟨_, fun u => agrees_shorter le (overwrite_seven u)⟩

private noncomputable def advance (u : Bool) : ℝ := if u then 1 / 512 else 3 / 512
noncomputable def heldWeights := ReadingPair.weights (fun _ => 0) advance

theorem held_tick_six (u : Bool) :
    heldWeights 5 (state (register false true) (cutPrefix u)) true = (if u then 1 / 512 else 3 / 512) := by
  cases u <;> rfl

theorem held_segments (u : Bool) : segment (register false true) heldWeights (cutPrefix u) =
    if u then 9 / 512 else 11 / 512 := by
  rw [segment_charge]
  rw [show (cutPrefix u).length = 5 from rfl, held_tick_six]
  cases u <;> norm_num [LastBit.spacing]

/-- At the last tested position the native bit is 1 and the dyadic substitute emits 0. -/
private theorem held_long :
    phaseWord 11 (segment (register false true) heldWeights (cutPrefix false)) = eight false ++ [true, false, false] ∧
    phaseWord 10 (segment (register false true) heldWeights (cutPrefix true)) = eight true ++ [true, false] := by
  simp only [held_segments, Bool.false_eq_true, if_false, if_true]
  constructor
  · refine phaseWord_of_interval (by norm_num) _ _ (by decide) ?_
    change (44 : ℝ) ≤ _ ∧ _ < 44 + 1
    norm_num
  · refine phaseWord_of_interval (by norm_num) _ _ (by decide) ?_
    change (18 : ℝ) ≤ _ ∧ _ < 18 + 1
    norm_num

/-- The first wrong pulse is numbered from one. -/
def FirstMiss (u : Bool) (n : ℕ) : Prop :=
  (∀ i < n, Agrees (register false true) heldWeights (cutPrefix u) i) ∧
    ¬Agrees (register false true) heldWeights (cutPrefix u) n

private theorem first_miss_of_traces {u k a b}
    (delivered : phaseWord (k + 1) (segment (register false true) heldWeights (cutPrefix u)) = a)
    (native : reference (k + 1) (cutPrefix u) = b) (prev : List.take k a = List.take k b) (miss : a ≠ b) :
    FirstMiss u (k + 1) := by
  have shorter := (congrArg (List.take k) delivered).trans (prev.trans (congrArg (List.take k) native).symm)
  have fit : Agrees (register false true) heldWeights (cutPrefix u) k := by
    simpa only [Agrees, phaseWord, reference, take_word _ (Nat.le_succ k)] using shorter
  exact ⟨fun i hi => agrees_shorter (by omega) fit, fun eq => miss (delivered.symm.trans (eq.trans native))⟩

theorem held_first_misses : FirstMiss false 11 ∧ FirstMiss true 10 :=
  ⟨first_miss_of_traces (k := 10) held_long.1 long_reference.1 rfl (by decide),
   first_miss_of_traces (k := 9) held_long.2 long_reference.2 rfl (by decide)⟩

theorem held_eight (u : Bool) : Agrees (register false true) heldWeights (cutPrefix u) 8 := by
  cases u
  · exact held_first_misses.1.1 8 (by decide)
  · exact held_first_misses.2.1 8 (by decide)

/-- Either named run can be the one that succeeds under overwrite. Its tick-six
charge, chosen in advance, adds the same increment on both runs. -/
theorem overwrite_can_match_either (u : Bool) :
    ∃ w, Agrees (register false false) w (cutPrefix u) 8 := by
  let w := ReadingPair.weights (fun _ => 0) (fun _ => advance u)
  have eq : segment (register false false) w (cutPrefix u) =
      segment (register false true) heldWeights (cutPrefix u) := by
    simp [segment_readingPair, w, heldWeights, ReadingPair.realized_readings]
  exact ⟨w, (congrArg (phaseWord 8) eq).trans (held_eight u)⟩

theorem held_wrong_lengths (u : Bool) : segment (register false true) heldWeights (cutPrefix u) ≠
    Real.logb 2 (ReadingPair.mark (cutPrefix u ++ [true]) / ReadingPair.mark (cutPrefix u)) := by
  intro eq
  have fit (k : ℕ) : Agrees (register false true) heldWeights (cutPrefix u) k := by
    rw [Agrees, eq, reference_log]
  cases u
  · exact held_first_misses.1.2 (fit 11)
  · exact held_first_misses.2.2 (fit 10)

end Landfall.NamedRuns
